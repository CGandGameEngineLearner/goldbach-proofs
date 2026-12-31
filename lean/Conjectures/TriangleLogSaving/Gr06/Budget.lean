import Conjectures.TriangleLogSaving.Gr06.Upper
import Conjectures.TriangleLogSaving.Gr06.Margin
import Conjectures.TriangleLogSaving.Gr06.BBasal
import Conjectures.TriangleLogSaving.Gr06.Net
import Conjectures.TriangleLogSaving.Gr06.Tune

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV

theorem uniformCount {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (A M : ℕ) (ha : 1 ≤ A) (hm : 1 ≤ M) (hd : ∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ M) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    ∀ (R P : Finset J) (f : J → (I → ℕ) → ℤ) (s : J → I → ℤ) (e : J → Prop),
    Aff f s → P ⊆ R → R.card ≤ 130 → Orderly P s e → frame N T R f → distinctRows R s →
    ∀ (l : I), (∀ j ∈ R, s j l = 1) →
    (∀ z ∈ grid I T M, ∀ j ∈ R, ∀ p : ℕ, p.Prime → p ∣ M → ¬(p:ℤ) ∣ f j z) →
    let G := grid I T M
    let w : ℝ := (G.filter (wins N R P f)).card
    a * (w * root N ^ (R.card+P.card)) ≤ G.card ∧ a * G.card ≤ w * root N ^ (R.card+P.card) := by
  obtain ⟨c,hc,u⟩ := basal (I:=I) (J:=J) A M ha hm hd
  obtain ⟨C,hC,v⟩ := upDry (I:=I) (J:=J) A M ha hm
  obtain ⟨a,hp,hl,h⟩ := tune c C hc hC
  refine ⟨a,hp,hl,?_⟩
  have ht : Tendsto (fun T : ℕ => A*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T ha) tendsto_id
  filter_upwards [u,v,ht.eventually h,ht.eventually_ge_atTop 15,eventually_ge_atTop M,
    approxNet (I:=I) (J:=J) A M ha] with T hlow hup hn ht hT he
  intro N R P f s e af sub b ord frm dis l lin reg G w
  have low := hlow R f s af b l lin (fun z hz => ⟨card_image_le,reg z hz⟩)
  have high := hup R f s b af frm dis l lin
  have hP := (card_le_card sub).trans b
  have hb := netBoth (M:=M) ht R P f frm sub hP
  have hg : 0 < (G.card:ℝ) := by
    unfold G
    rw [card_grid]
    exact_mod_cast pow_pos (cells_size T M hm hT).1 _
  have hv : 0 ≤ net N T M R P f :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hb.1) (by norm_num)
  have h0 : 0 ≤ net N T M R ∅ f :=
    sum_nonneg fun _ _ => by simp [value]; split <;> norm_num
  have hx := hn _ _ b hP _ _ w _ hg h0 hv (Nat.cast_nonneg _)
    (he hT hm R P f s e af sub b ord frm) hb.2 hb.1 high
  exact ⟨hx.1,hx.2 low⟩
end PairV
