import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M22_Wave

/-!
Attribution: ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2`
(Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/C08/Section/{OptimalDefs,Task,Optimizer}.lean`
+ `C08/Core/{ActionDefs,KernelDefs,RotorDefs,InputDefs}.lean`
+ `Pressure/Defs.lean` + transitive pure proof dependencies bundled in
`Conjectures.Bsd.ClosureC08OptimizerTheory.{M01_Foundation..M22_Wave}`.
-/

theorem Conjectures.Bsd.ClosureC08OptimizerTheory :
    Conjectures.Bsd.RadcomC08Spine.OptimizerTheory := by
  have hTensor : Conjectures.Bsd.SeedC03.TensorPressureTheory :=
    Conjectures.Bsd.SeedC03.tensorPressureTheory
  have hCore : Conjectures.Bsd.SeedC03.C08.CoreTheory :=
    Conjectures.Bsd.SeedC03.C08.CoreTasks.coreTheory
      Conjectures.Bsd.RadcomC08Spine.Rotor.atlas_task
      Conjectures.Bsd.RadcomC08Spine.Rotor.passage_provider
      Conjectures.Bsd.SeedC03.Rotor.audit_task
      Conjectures.Bsd.SeedC03.actionTask
      Conjectures.Bsd.RadcomC08Spine.Rotor.FusionProof.provide
      Conjectures.Bsd.RadcomC08Spine.Rotor.KernelProof.provide
      Conjectures.Bsd.RadcomC08Spine.Rotor.GainProof.provide
      Conjectures.Bsd.SeedC03.C08.CoreTasks.focus
  have hSection : Conjectures.Bsd.SeedC03.C08.SectionTheory :=
    @Conjectures.Bsd.SeedC03.C08.sectionTheory hCore hTensor
  have hSH : Conjectures.Bsd.SeedC03.C09.SoftHard.Service.{0} :=
    @Conjectures.Bsd.SeedC03.C09.SoftHard.service.{0} hTensor
  exact @Conjectures.Bsd.SeedC03.C08.optimizerTheory hTensor hCore hSection hSH
