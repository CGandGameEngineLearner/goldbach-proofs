import Conjectures.TriangleLogSaving.Gr06.Dense
import Conjectures.TriangleLogSaving.Gr06.Combine

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV

private lemma resRoll (T : ℕ) (z : Var → ℕ) (i : Fin 7) (x y : ℕ) :
    restricted T i false (repl (.base i) (repl .roll z x) y) ↔
      restricted T i false (repl (.base i) z y) := by
  have e : repl (.base i) (repl .roll z x) y = repl .roll (repl (.base i) z y) x := by
    ext k
    by_cases hk : k = Var.roll
    · subst k; simp [repl]
    by_cases he : k = Var.base i
    · subst k; simp [repl]
    simp [repl,hk,he]
  rw [e,rolled]

private lemma armsBounds {N : ℕ} {v : V} (h : RangeData N v) :
    (arms v).card ≤ 8 ∧ ∀ t ∈ arms v, |t| ≤ N := by
  constructor
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp
  have hh := h.ss
  have hd := h.ds
  intro t ht
  simp [arms,Fin.exists_fin_succ,show D v 0 = 0 from rfl] at ht
  rw [abs_le];omega

private lemma updated {I : Type} [Fintype I] [DecidableEq I] {T M : ℕ} (z : I → ℕ) :
    z ∈ grid I T M → ∀ a x, x ∈ cells T M → repl a z x ∈ grid I T M :=
  fun h a _ hx => repl_grid h a hx

theorem harvest : ∃ k : ℝ, 0 < k ∧ ∀ᶠ T : ℕ in atTop, wheel ∣ T →
    let N := scale*T
    ∃ z w : Var → ℕ, z ∈ grid Var T wheel ∧ w ∈ grid Var T wheel ∧
      let v := sample (model T) z
      let u := sample (model T) w
      H v + S v = H u + S u ∧ D v = D u ∧ S v ≠ S u ∧
      (∀ x ∈ arms v, ∀ y ∈ arms v, (S u-S v) ∣ x-y → x=y) ∧
      ∀ i : Fin 7, k*N ≤ ((pool T z i ∩ pool T w i).card:ℝ) * root N^(if i.val < 4 then 20 else 78) := by
  obtain ⟨a,ha,ha1,h⟩ := dense
  obtain ⟨c,hc,hg⟩ := pairing scale wheel (by norm_num [scale]) wp a ha ha1
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,hg] with T ht hd hh hw
  intro N
  have hu := @updated Var _ _ T wheel
  have hk := fun z => @kept T ht z
  have hb := fun z => @bounds T wheel (model T) z
  have hco := combine ht
  specialize hd hw
  generalize grid Var T wheel = G at hu hk hb hco hd ⊢
  obtain ⟨z,hz,S,hs,hsz,ok⟩ := hd
  let v := sample (model T) z
  have hv : RangeData N v := place ht (fun i => (hb z hz i).1)
  obtain ⟨hd1,hd2⟩ := armsBounds hv
  let F (i : Fin 7) (x : ℕ) := (cells T wheel).filter fun y =>
     rowok T i (repl (.base i) (repl .roll z x) y)
  let B (i : Fin 7) := (cells T wheel).filter fun y =>
     restricted T i false (repl (.base i) z y)
  have sub : ∀ i, ∀ x ∈ S, F i x ⊆ B i := by
    intro i x hx y hy
    obtain ⟨hy,hrow⟩ := mem_filter.mp hy
    have hh' := hu _ (hu _ hz .roll x (hs hx)) (.base i) y hy
    exact mem_filter.mpr ⟨hy,(resRoll T z i x y).mp (hk _ hh' i hrow)⟩
  obtain ⟨x,hx,y,hy,hne,hsep,hcnt⟩ := hh S F B (arms v) hs hsz hd1 hd2 sub (by
    intro i x hx
    have f := (ok x hx).2 i false
    have g := (ok x hx).2 i true
    simp only [resRoll] at f
    simp only [wide,filter_true] at g
    exact ⟨f,g⟩)
  exact ⟨_,_,hu z hz .roll x (hs hx),hu z hz .roll y (hs hy),
    hco z x y c hz (hs hx) (hs hy) hne hsep hcnt⟩

end PairV
