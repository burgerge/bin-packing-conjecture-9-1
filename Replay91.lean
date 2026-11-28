import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- 使用 Lean 自带的常量依赖遍历；互归纳类型还须纳入整个定义块。 -/
private partial def closure (env : Environment) (todo : List Name)
    (acc : Std.HashMap Name ConstantInfo := {}) : IO (Std.HashMap Name ConstantInfo) := do
  match todo with
  | [] => return acc
  | n :: tail =>
    if acc.contains n then return ← closure env tail acc
    let some ci := env.find? n | throw <| IO.userError s!"找不到依赖 {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"证明依赖非安全常量 {n}"
    if ci.isAxiom && !([ `propext, `Classical.choice, `Quot.sound ] : List Name).contains n then
      throw <| IO.userError s!"出现额外公理 {n}"
    let extra := match ci with
      | .inductInfo i => i.all
      | .ctorInfo i => [i.induct]
      | .recInfo i => i.all
      | _ => []
    let deps := ci.getUsedConstantsAsSet.toList
    closure env (extra ++ deps ++ tail) (acc.insert n ci)

/-- 从空环境重放主定理的完整传递依赖，Lean 内核重新检查证明项。 -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modName := (args[0]?.getD "Conjecture91").toName
  let thm := (args[1]?.getD "Bin91.conjecture91_false").toName
  withImportModules #[{module := modName}] {} fun env => do
    let decls ← closure env [thm]
    IO.println s!"待重放常量 {decls.size}"
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay decls
    let some (.thmInfo _) := checked.find? thm | throw <| IO.userError "主定理未进入重放后的环境"
    let axioms := decls.toList.filterMap fun (n,c) => if c.isAxiom then some n else none
    IO.println s!"内核接受 {thm}；依赖公理 {axioms}"

