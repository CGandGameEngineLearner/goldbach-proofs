-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.RemoteFields.Degeneration
import GaussianModel.Foundations.Nullstellensatz.Spins.Basic

noncomputable section
namespace Maass.Remote.Average
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Places MeasureTheory Finset

section
variable {L K : Lin} [Tensor L] [Tensor K] {P : Spins} {Y : L.Sub Unit}

variable (o : On (P.sites {0}) Y) (A : Finset ℕ)
include o

theorem on_prodOn : On (P.sites A) (prodOn P Y A) := (On _).finsetInf fun n _ => P.on_mono (P.on_copy o n)

theorem rk_prodOn : rk (prodOn P Y A) = rk Y ^ #A := by
  induction A using cons_induction with
  | empty => simp [prodOn]
  | cons n A k ih => rw [prodOn, inf_cons, ← prodOn, (P.indep (P.on_copy o n) (on_prodOn o A)).rk_inf, ih, Emb.rk_eq, card_cons, pow_succ']

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {J K : L.Place → ℝ} (X Z : L.Sub Unit)

end Maass.Remote.Average
