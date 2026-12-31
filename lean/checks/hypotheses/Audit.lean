import Hand
/- Audit.lean -- every declaration of the store (Store*.lean, the modules of stores.txt) and of Hand.lean: the axioms it rests on, through all it
   uses. Only propext, Classical.choice and Quot.sound may stand there; `sorry` and `native_decide` show as others.
   check.py puts the import lines of the modules of stores.txt above. One line per bad declaration, then the count. -/
open Lean Elab Command
elab "audit" : command => do
  let env ← getEnv
  let mut n : Nat := 0; let mut m : Nat := 0; let mut bad : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!.toString
    unless mod.startsWith "Store" || mod == "Hand" do continue
    m := m + 1
    for c in env.header.moduleData[i]!.constNames do
      n := n + 1
      let ax := (← liftCoreM (collectAxioms c)).filter fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound
      unless ax.isEmpty do bad := bad.push s!"OTHER AXIOMS {mod} {c} {ax.toList}"
  for b in bad do IO.println b
  IO.println s!"AUDIT {m} modules, {n} declarations, {bad.size} with other axioms"
set_option maxHeartbeats 0 in
audit
