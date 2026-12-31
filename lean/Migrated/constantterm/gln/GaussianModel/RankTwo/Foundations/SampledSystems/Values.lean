-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.SampledSystems.Basic

noncomputable section
namespace Maass.Sys
open GaussianFoundations GaussianFoundations.Galois RankTwoForms

variable {Ω K : Lin} [Tensor Ω] [Tensor K] {P Q ι : Type} [Finite ι] {α : Type*} {k F : SubField Ω} {X Y : Sys Ω} {N A : Ω.Sub Unit}
  (σ : PartialFieldEmb k K) (x : P → PPoint F K)

theorem _root_.RankTwoForms.hasLim_values {A : Ω.Sub ι} (a : F A) : HasLim fun z => x z A := let ⟨_, c, o⟩ := exists_on A; .of_on c fun z => (x z).on a o

def values (X : Sys Ω) : Samp K P := sampledSystem₂ (σ X.source) fun z => x z X.kernel

theorem values_sys (n : k N) (a : F A) : (sys N A).values σ x = sampledSystem₂ (σ N) fun z => x z A := by
  obtain ⟨g, p, q⟩ := exists_perm N A
  have := hasLim_values x a
  simp only [values, p, q, σ.map_perm g n, (x _).map_perm g a, sampled_perm]

@[simp] theorem values_one : (1 : Sys Ω).values σ x = 1 := by simp [one_def, values_sys σ x k.top F.bot, Samp.one_def]

theorem values_mul (h : X.Over k F) (h' : Y.Over k F) : (X * Y).values σ x = X.values σ x * Y.values σ x := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  obtain ⟨p, q, -⟩ := over_sys.1 h
  obtain ⟨p', q', -⟩ := over_sys.1 h'
  have := hasLim_values x q; have := hasLim_values x q'
  rw [sys_mul n a n' a', values_sys σ x p q, values_sys σ x p' q', values_sys σ x (k.inf p p') (F.sup q q'),
    sampledSystem_mul (σ.on p n) (fun z => (x z).on q a) (σ.on p' n') fun z => (x z).on q' a']
  simp only [σ.map_inf p p', (x _).map_sup_of_indep q q' ⟨S, a, a'⟩]

theorem IsSub.values (s : X.IsSub k Y) (h : Y.Over k F) : (X.values σ x).IsSub (Y.values σ x) := by
  obtain ⟨C, N, A, c, l, rfl, rfl⟩ := s
  obtain ⟨n, a, -⟩ := over_sys.1 h
  have := hasLim_values x a
  rw [values_sys σ x c a, values_sys σ x n a]; exact Samp.isSub_sampled_of_le (σ.mono c n l)

variable {σ x} {z : P}

end Maass.Sys
