import Engine
/- Sat.lean -- `sat% <statement> "<path>"`: the proposition "the assumptions on this chain of the statement hold together", read off
   the statement itself (so a changed statement breaks its instance), for instances written by hand. -/
open Lean Meta Elab Term HY
elab "sat% " n:ident p:str : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let ci ← getConstInfo c
  let ty := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => levelZero)
  sat (← getEnv) ty (pathOf p.getString)
