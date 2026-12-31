import Book
import Chains
/- Slots.lean -- for every branch of the statements in LIST (one full name per line): its path and what stands on the way.
     . #k x : T   a variable: it needs a value        ! #k h : P   an assumption: it needs a proof        E x : …   given by the statement itself
   The names and the positions `#k` are the slots of hypotheses/values.tsv.   LIST=<file> OUT=<file> -/
open Lean Meta HY
/- per branch: the binders on the way -/
partial def go (env : Environment) (e : Expr) (path : List Step) (acc : Array String) (k : Nat := 1) : MetaM (Array String) := do
  match path with
  | [] => return acc
  | s :: rest =>
    let e ← openE env e
    let pp (t : Expr) : MetaM String := do
      let f ← ppExpr t
      return " ".intercalate (((f.pretty 100000).replace "\n" " ").splitOn " " |>.filter (· ≠ ""))
    match s, e with
    | .all, .forallE n t b bi =>
      let p ← isProp t
      withLocalDecl n bi t fun x => do
        let str ← pp t
        go env (b.instantiate1 x) rest (acc.push s!"{if p then "!" else "."} #{k} {n.eraseMacroScopes} : {str}") (k+1)
    | .ex, _ =>
      let f := e.getArg! 1
      let n := match f with | .lam n .. => n | _ => `x
      withLocalDeclD n (e.getArg! 0) fun x => do
        let b := f.beta #[x]
        let a := s!"E {n} : {← pp (e.getArg! 0)} with {← pp b}"
        withLocalDeclD `h b fun _ => go env b rest (acc.push a) k
    | .andL, _ | .iffL, _ | .orL, _ => go env (e.getArg! 0) rest acc k
    | .andR, _ | .iffR, _ | .orR, _ => go env (e.getArg! 1) rest acc k
    | _, _ => throwError "path"
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let h ← IO.FS.Handle.mk ((← IO.getEnv "OUT").getD "slots.txt") .write
  for l in ← IO.FS.lines ((← IO.getEnv "LIST").getD "") do
    let some ci := env.find? l.trimAscii.toString.toName | continue
    for p in ← chains env ci.type do
      let a ← withOptions (fun o => o.setBool `pp.proofs false) <| withCurrHeartbeats <| go env ci.type p #[]
      h.putStr s!"## {l}\t{pathStr p}\n"
      for x in a do h.putStr s!"{x}\n"
