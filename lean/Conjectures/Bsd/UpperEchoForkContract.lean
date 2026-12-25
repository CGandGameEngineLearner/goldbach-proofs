import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

theorem Conjectures.Bsd.UpperEchoForkContract : (Conjectures.Bsd.UpperPorEchoV1.Echo.PeEchoForkContract) := by
  unfold Conjectures.Bsd.UpperPorEchoV1.Echo.PeEchoForkContract
  refine ⟨?_, ?_, ?_⟩
  · intro L M N _ _ _ dimL dimM dimN hM hN fk S T botL botM botN hf hg
    have h1 : dimM (fk.f S ⊔ fk.f T) ≤ dimM (fk.f (S ⊔ T)) :=
      hM (sup_le (fk.monoF le_sup_left) (fk.monoF le_sup_right))
    have h2 : dimN (fk.g S ⊔ fk.g T) ≤ dimN (fk.g (S ⊔ T)) :=
      hN (sup_le (fk.monoG le_sup_left) (fk.monoG le_sup_right))
    have e1 := fk.dim_add (S ⊔ T)
    have e2 := fk.dim_add T
    have e3 := fk.dim_add S
    have e4 := fk.dim_add botL
    rw [hf, hg] at e4
    refine ⟨?_, ?_⟩
    · unfold Conjectures.Bsd.UpperPorEchoV1.Echo.supLeak
      linarith
    · linarith
  · intro L M N _ _ _ dimL dimM dimN fk U h1 h2 h3
    have e := fk.dim_add U
    constructor <;> linarith
  · intro I s w a b c hw hab
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hmul := mul_le_mul_of_nonneg_left (hab i hi) (hw i hi)
    have hdist := mul_add (w i) (a i) (b i)
    linarith
