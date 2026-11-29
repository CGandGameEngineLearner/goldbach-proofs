import ElevenTwelfths.Unconditional
import Lean.DeclarationRange
import Lean.Elab.Command
import Lean.Util.FoldConsts

open Lean Elab Command

private def sourceModule? (env : Environment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name
  let mod ← env.header.moduleNames[idx.toNat]?
  let str := mod.toString
  if str.startsWith "OAI." || str.startsWith "ElevenTwelfths." ||
      str.startsWith "RellichKondrachov." then
    some mod
  else
    none

elab "#source_closure " root:ident : command => do
  let env ← getEnv
  if (env.find? root.getId).isNone then
    throwError "Unknown root declaration {root.getId}."
  let mut pending := #[root.getId]
  let mut seen : Std.HashSet Name := {}
  let mut rows := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then
      continue
    seen := seen.insert name
    let some mod := sourceModule? env name | continue
    let some info := env.find? name | continue
    if let some ranges ← findDeclarationRanges? name then
      let p := ranges.range
      rows := rows.push s!"{mod}	{name}	{p.pos.line}	{p.pos.column}	{p.endPos.line}	{p.endPos.column}"
    else
      rows := rows.push s!"{mod}	{name}	0	0	0	0"
    for dep in info.getUsedConstantsAsSet do
      pending := pending.push dep
  logInfo m!"{rows.size} source declarations"
  liftIO <| IO.FS.writeFile "proof-declaration-closure.tsv" (String.intercalate "
" rows.toList)
  let mut allRows := #[]
  for (name, _) in env.constants do
    let some mod := sourceModule? env name | continue
    let some ranges ← findDeclarationRanges? name | continue
    let p := ranges.range
    allRows := allRows.push s!"{mod}	{name}	{p.pos.line}	{p.pos.column}	{p.endPos.line}	{p.endPos.column}"
  liftIO <| IO.FS.writeFile "proof-all-declarations.tsv" (String.intercalate "\n" allRows.toList)
  let sourceNamespaces := env.getNamespaces.toList.map Name.toString |>.filter fun name =>
    name.startsWith "OAI" || name.startsWith "ElevenTwelfths" || name.startsWith "RellichKondrachov"
  liftIO <| IO.FS.writeFile "proof-namespaces.txt" (String.intercalate "\n" sourceNamespaces)

#source_closure ElevenTwelfths.dirichletL_ne_zero_of_re_gt_elevenTwelfths

