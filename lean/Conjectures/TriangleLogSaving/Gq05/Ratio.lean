import Conjectures.TriangleLogSaving.Gq05.Net
import Conjectures.TriangleLogSaving.Gq05.Peel
import Conjectures.TriangleLogSaving.Gq05.Budget

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace VertexQ

open scoped Topology

open Crown
open EngineQ

theorem ratio {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] (A M : ℕ)
    (ha : 1 ≤ A) (hm : 1 ≤ M) (hd : ∀ p : ℕ, p.Prime → p ≤ 300 → p ∣ M) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℕ in atTop, let N := A*T
    ∀ (R P W : Finset J) (f : J → (I → ℕ) → ℤ) (s : J → I → ℤ) (e : J → Prop),
    Aff f s → P ⊆ R → W ⊆ R → R.card ≤ 103 → Orderly P s e → frame N T R f →
    ∀ (l : I), (∀ j ∈ R, s j l = 1) →
    (∀ z ∈ grid I T M, ∀ j ∈ R, ∀ p : ℕ, p.Prime → p ∣ M → ¬(p:ℤ) ∣ f j z) →
    ∀ (i : I), (∀ j ∈ W, s j i = 1 ∨ s j i = -1) → (∀ j ∈ R \ W, s j i = 0) →
    let G := grid I T M
    0 < (G.filter (wins N R P f)).card ∧
    a * (G.filter (wins N (R \ W) (P \ W) f)).card ≤
     ((G.filter (wins N R P f)).card:ℝ)*root N^(W.card+(W ∩ P).card) := by
  obtain ⟨b,hb,ub⟩ := margin
  obtain ⟨d,hd',eb⟩ := basal (I:=I) (J:=J) A M ha hm hd
  obtain ⟨h,hh,ep⟩ := peel (I:=I) (J:=J) A M ha hm hd
  obtain ⟨a,hv,ew⟩ := budget b d h hb hd' hh
  refine ⟨a,hv,?_⟩
  have ht : Tendsto (fun T : ℕ => A*T) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_mul_of_pos_left T ha) tendsto_id
  filter_upwards [ht.eventually ub,ht.eventually ew,eb,ep,approxNet (I:=I) (J:=J) A M ha,
    eventually_ge_atTop M,ht.eventually_ge_atTop 15] with T cg useB bg pg hn ht h15
  intro N R P W f s e af sub sub' sz ord frm l al reg i si so G
  have sr : R.card ≤ 130 := by omega
  have hP : P.card ≤ 130 := (card_le_card sub).trans sr
  have hm' : W.card ≤ 130 := (card_le_card sub').trans sr
  have base := bg R f s af l al (fun z hz => ⟨card_image_le.trans sz,reg z hz⟩)
  have he := pg R W f s af sub' sr i si so reg
  specialize hn ht hm
  have full := hn R P f s e af sub sr ord frm
  have sub1 : P \ W ⊆ R \ W := sdiff_subset_sdiff sub Subset.rfl
  have sub2 : P \ W ⊆ P := sdiff_subset
  have sub3 : R \ W ⊆ R := sdiff_subset
  have ord' : Orderly (P \ W) s e := by
    intro k hk
    obtain ⟨u,v,q,r,t,w,y,z⟩ := ord k (sub2 hk)
    exact ⟨u,v,q,r,t,w,y,fun j hj => z j (sub2 hj)⟩
  have frm' : frame N T (R \ W) f := fun z hz j hj => frm z hz j (sub3 hj)
  have part := hn _ _ f s e af sub1 ((card_le_card sub3).trans sr) ord' frm'
  have plus : (P \ W).card + (W ∩ P).card = P.card := by
    rw [inter_comm,card_sdiff_add_card_inter]
  have hp : 0 < (G.card:ℝ) := by
    have := (cells_size T M hm ht).1
    rw [show G.card = _ from card_grid I T M]
    positivity
  have pos (R' : Finset J) : 0 ≤ net N T M R' ∅ f :=
    sum_nonneg fun _ _ => by simp [value]; split <;> norm_num
  obtain ⟨hh₁,hh₂⟩ := netBoth (M:=M) h15 R P f frm sub hP
  have upper := (netBoth (M:=M) h15 _ _ f frm' sub1 ((card_le_card sub2).trans hP)).1
  have hb' := useB (P \ W).card (W ∩ P).card W.card (plus.le.trans hP) hm' cg
    _ _ _ ((G.filter (wins N R P f)).card:ℝ)
    ((G.filter (wins N (R \ W) (P \ W) f)).card:ℝ)
    (pos _) (pos _) hp base he
  rw [plus] at hb'
  obtain ⟨z,v⟩ := hb' (by linarith only [hh₂,(abs_le.mp full).2]) (upper.trans
    (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp part).1]) (by positivity)))
  exact ⟨by exact_mod_cast z,v⟩

end VertexQ
