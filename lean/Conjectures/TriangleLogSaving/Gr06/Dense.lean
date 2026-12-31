import Conjectures.TriangleLogSaving.Gr06.Cut
import Conjectures.TriangleLogSaving.Gr06.Pairing
import Conjectures.TriangleLogSaving.Gr06.SelectAll
import Conjectures.TriangleLogSaving.Gr06.Quant

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV

private lemma balance {a r g w y : ℝ} {n m l : ℕ} (ha : 0 < a) (hr : 1 ≤ r)
    (hw : 0 ≤ w) (h : l ≤ n+m)
    (hx : a*g ≤ w*r^l) (hu : a*(y*r^n) ≤ g) :
    a^2/r^m*y ≤ w := by
  have hp : 0 < r := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hp n)
  calc
    _ = a*(a*(y*r^n)) := by ring
    _ ≤ a*g := mul_le_mul_of_nonneg_left hu ha.le
    _ ≤ w*r^l := hx
    _ ≤ w*r^(n+m) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr h) hw
    _ = _ := by rw [pow_add]; ring

private lemma down {I J : Type} [DecidableEq J] {P : I → Prop} {R : Finset J} {Q : I → J → Prop}
    (h : ∀ i, P i → ∀ j ∈ R, Q i j) (W : Finset J) : ∀ i, P i → ∀ j ∈ R \ W, Q i j :=
  fun i hi j hj => h i hi j (mem_sdiff.mp hj).1

theorem dense :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
      let R := root (scale*T)
      ∃ z ∈ grid Var T wheel, ∃ S ⊆ cells T wheel,
       a/R^128/2 * (cells T wheel).card ≤ (S.card:ℝ) ∧
       ∀ x ∈ S, let w := repl Var.roll z x
       (∀ i, rowok T i w) ∧ ∀ i b,
        taxRate a R i b /32 * ((cells T wheel).filter
           (fun y => restricted T i b (repl (.base i) w y))).card ≤
          (((cells T wheel).filter (fun y => rowok T i (repl (.base i) w y))).card:ℝ) := by
  have sc : 1 ≤ scale := by norm_num [scale]
  have wd (p : ℕ) (hp : p.Prime) (h : p ≤ 300) : p ∣ wheel :=
    dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨h,hp⟩)
  obtain ⟨a,ha,hl,h⟩ := uniformCount (I:=Var) (J:=K) scale wheel sc wp wd
  refine ⟨a,ha,hl,?_⟩
  have tr : Tendsto root atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h,eventually_ge_atTop wheel,atScale.eventually (tr.eventually_ge_atTop 1)]
     with T hu hT hr hw
  intro R
  have ht := wp.trans_le hT
  let f := valAt (model T)
  have hb := fun z => @bounds T 1 (model T) z
  have hd := fun z => @bounds T wheel (model T) z
  have he := fun z => @measureRows T ht z
  have hh := rowSizes
  have hsize : rows.card ≤ 130 := by omega
  have hf : frame (scale*T) T rows f := by
    unfold frame
    generalize grid Var T 1 = G at hb ⊢
    intro z hz j _
    exact space (place ht (fun i => (hb z hz i).1)) j
  have hg : ∀ z ∈ grid Var T wheel, ∀ j ∈ rows, ∀ p : ℕ,
      Nat.Prime p → p ∣ wheel → ¬(p:ℤ) ∣ f j z :=
    by
      generalize grid Var T wheel = G at hd ⊢
      intro z hz j _
      exact (initial hw (v := sample (model T) z) (fun i => (hd z hz i).2)).1 j
  have hfull := (hu rows chosen f slope early (affine _) hh.2 hsize directions
    hf separated .line (fun j _ => along j) hg).2
  have hpart (i : Fin 7) (b : Bool) :=
    let W := removed i b
    hu (rows \ W) (chosen \ W) f slope early (affine _)
      (sdiff_subset_sdiff hh.2 Subset.rfl) ((card_le_card sdiff_subset).trans hsize)
      (by
        intro k hk
        obtain ⟨u,v,h1,h2,h3,h4,h5,h6⟩ := directions k (mem_sdiff.mp hk).1
        exact ⟨u,v,h1,h2,h3,h4,h5,fun j hj => h6 j (mem_sdiff.mp hj).1⟩)
      (by
        unfold frame at hf ⊢
        generalize grid Var T 1 = A at hf ⊢
        exact down hf W)
      (fun j hj k hk => separated j (mem_sdiff.mp hj).1 k (mem_sdiff.mp hk).1)
      .line (fun j _ => along j) (by
        generalize grid Var T wheel = B at hg ⊢
        exact down hg W)
  have g := @selectAll Var _ _ T wheel Var.base .roll (rowok T) (restricted T)
    (taxRate a R) (by intro i b; unfold taxRate; change 1 ≤ R at hr; positivity)
    (a/R^128) (by change 1 ≤ R at hr; positivity)
  change 1 ≤ R at hr
  have hrp : 0 < R := by linarith

  generalize grid Var T wheel = G at g he hfull hpart ⊢
  have eq : G.filter (wins (scale*T) rows chosen f) = G.filter (fun z => ∀ i, rowok T i z) :=
    filter_congr fun z hz => (he z hz).1
  rw [hh.1,eq] at hfull
  refine g ?_ (cells_size T wheel wp hT).1 (fun z _ i j e y _ => others T z i j e y) ?_
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hfull
  · intro i b
    have hx := (hpart i b).1
    have eq' : G.filter (wins (scale*T) (rows \ removed i b) (chosen \ removed i b) f) =
        G.filter (fun z => (∀ j, j ≠ i → rowok T j z) ∧ restricted T i b z) :=
      filter_congr fun z hz => (he z hz).2 i b
    rw [eq'] at hx
    exact balance ha hr (Nat.cast_nonneg _) (priceSize i b) hfull hx

end PairV
