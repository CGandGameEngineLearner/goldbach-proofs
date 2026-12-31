import Conjectures.TriangleLogSaving.Gr01
import Conjectures.TriangleLogSaving.Gc07
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GC08Tools
open Finset
noncomputable section

abbrev Node := Finset ℤ × Finset ℤ
def cv (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) := ∑ j ∈ C, f j * g (z-j)
def ind (A : Finset ℤ) (z : ℤ) := if z ∈ A then (1:ℝ) else 0
def closed (C H : Finset ℤ) (f g : ℤ → ℝ) (X Y : Finset ℤ) :=
  ∃ v : ℤ → ℝ, (∀ z ∈ Y, 0 ≤ v z) ∧
  (∀ z ∉ Y, v z = 0) ∧ ∀ z : ℤ, cv C f (ind X) z = cv H g v z
def fits (P E : Finset ℤ) (p : ℤ) (a : Node) :=
  (∀ j ∈ a.1, p+j ∈ P) ∧ (∀ j ∈ a.2, p+j ∈ E)
def subsetHits (n : ℕ) (P E : Finset ℤ) (a : Node) :=
  @Finset.filter ℕ (fun x => fits P E (x : ℤ) a) (fun _ => Classical.propDecidable _) (Finset.Icc 0 n)
def weight (m k : ℕ) (δ : ℝ) := (3:ℝ)*m+(k:ℝ)/2-δ
def target (b : ℕ) (ε : ℝ) := ((b:ℝ)+1)/2-ε

end
end GC08Tools

namespace GC08Tools
open Finset
noncomputable section

private theorem cv_outer (A B : Finset ℤ) (f g u : ℤ → ℝ) (z : ℤ) :
    cv A f (cv B g u) z = cv B g (cv A f u) z := by
  simp only [cv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [sub_right_comm z a b, mul_left_comm]

private theorem cv_comm {A B : Finset ℤ} {f g : ℤ → ℝ}
    (hf : ∀ i ∉ A, f i = 0) (hg : ∀ i ∉ B, g i = 0) :
    cv A f g = cv B g f := by
  funext z
  have aux (C D : Finset ℤ) (u v : ℤ → ℝ) (hv : ∀ i ∉ D, v i = 0) :
      cv C u v z = ∑ j ∈ C.filter (fun j => z-j ∈ D), u j * v (z-j) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro j hj hh
    exact mul_eq_zero_of_right _ (hv _ (fun h => hh (mem_filter.mpr ⟨hj,h⟩)))
  rw [aux A B f g hg, aux B A g f hf]
  refine sum_bij' (fun i _ => z-i) (fun i _ => z-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h₂, by simpa using h₁⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h₂, by simpa using h₁⟩
  · intro i _
    exact sub_sub_cancel z i
  · intro i _
    exact sub_sub_cancel z i
  · intro i _
    rw [sub_sub_cancel, mul_comm]

private theorem cv_lead {A B : Finset ℤ} {f g : ℤ → ℝ}
    (ha : A.Nonempty) (hb : B.Nonempty) (hf : ∀ i ∈ A, f i ≠ 0)
    (hg : ∀ i ∈ B, g i ≠ 0) (hg0 : ∀ i ∉ B, g i = 0) :
    cv A f g (A.min' ha + B.min' hb) ≠ 0 := by
  unfold cv
  rw [sum_eq_single_of_mem (A.min' ha) (min'_mem A ha)]
  · rw [add_sub_cancel_left]
    exact mul_ne_zero (hf _ (min'_mem A ha)) (hg _ (min'_mem B hb))
  · intro j hj hj'
    apply mul_eq_zero_of_right
    apply hg0
    intro h
    have := min'_le A j hj
    have := min'_le B _ h
    omega

private theorem cv_finite {A B : Finset ℤ} {f g : ℤ → ℝ}
    (hg : ∀ i ∉ B, g i = 0) :
    ∀ i ∉ (A ×ˢ B).image (fun t => t.1 + t.2), cv A f g i = 0 := by
  intro i hi
  refine sum_eq_zero fun j hj => mul_eq_zero_of_right _ (hg _ ?_)
  exact fun h => hi (mem_image.mpr ⟨(j,i-j),mem_product.mpr ⟨hj,h⟩,by dsimp; omega⟩)

private theorem cv_cancel {A B H : Finset ℤ} {g u v : ℤ → ℝ}
    (hh : H.Nonempty) (hg : ∀ i ∈ H, g i ≠ 0) (hu : ∀ i ∉ A, u i = 0)
    (hv : ∀ i ∉ B, v i = 0) (he : ∀ z, cv H g u z = cv H g v z) :
    ∀ z, u z = v z := by
  let D := (A ∪ B).filter (fun z => u z ≠ v z)
  have mem (z : ℤ) (h : u z ≠ v z) : z ∈ D := by
    refine mem_filter.mpr ⟨?_,h⟩
    by_contra hn
    exact h ((hu _ (fun ha => hn (mem_union_left _ ha))).trans
      (hv _ (fun hb => hn (mem_union_right _ hb))).symm)
  intro z
  by_contra hn
  have hd : D.Nonempty := ⟨z,mem z hn⟩
  apply cv_lead (g := fun j => u j - v j) hh hd hg
    (fun _ hj => sub_ne_zero.mpr (mem_filter.mp hj).2)
    (fun j hj => sub_eq_zero.mpr (by_contra fun h => hj (mem j h)))
  simp only [cv, mul_sub, sum_sub_distrib, sub_eq_zero]
  exact he _

private theorem off_ind (A : Finset ℤ) : ∀ z ∉ A, ind A z = 0 :=
  fun _ h => by simp [ind,h]

theorem switchCert {P E C H X Y : Finset ℤ} {f g w : ℤ → ℝ}
    (hC : C.Nonempty) (hH : H.Nonempty) (hf : ∀ j ∈ C, f j ≠ 0)
    (hg : ∀ j ∈ H, g j ≠ 0) (hw0 : ∀ j ∉ E, w j = 0)
    (he : ∀ z, cv C f (ind P) z = cv H g w z) (hx : 0 ∈ X)
    (hc : closed C H f g X Y) :
    ∃ Z : Finset ℤ, Z ⊆ Y ∧ Z.Nonempty ∧ ∃ v : ℤ → ℝ, (∀ j ∈ Z, 0 < v j) ∧
      ∀ z, cv Z v (ind P) z = cv X (ind X) w z := by
  obtain ⟨v,hv,hv0,hev⟩ := hc
  let Z := Y.filter fun z => 0 < v z
  have hz0 : ∀ j ∉ Z, v j = 0 := by
    intro j hj
    by_cases h : j ∈ Y
    · exact le_antisymm (le_of_not_gt fun h' => hj (mem_filter.mpr ⟨h,h'⟩)) (hv _ h)
    · exact hv0 _ h
  refine ⟨Z,filter_subset _ _,?_,v,fun _ hj => (mem_filter.mp hj).2,?_⟩
  · by_contra hz
    have hz' (j : ℤ) := hz0 j (fun h => hz ⟨j,h⟩)
    apply cv_lead hC (show X.Nonempty from ⟨0,hx⟩) hf
      (fun j hj => by simp [ind,hj]) (off_ind X)
    rw [hev]
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (hz' _)
  · apply cv_cancel hH hg (cv_finite (off_ind P)) (cv_finite hw0)
    intro z
    calc
      _ = cv H g (cv P (ind P) v) z := by rw [cv_comm hz0 (off_ind P)]
      _ = cv P (ind P) (cv H g v) z := cv_outer _ _ _ _ _ _
      _ = cv P (ind P) (cv C f (ind X)) z := by rw [funext hev]
      _ = cv C f (cv P (ind P) (ind X)) z := cv_outer _ _ _ _ _ _
      _ = cv C f (cv X (ind X) (ind P)) z := by rw [cv_comm (off_ind P) (off_ind X)]
      _ = cv X (ind X) (cv C f (ind P)) z := cv_outer _ _ _ _ _ _
      _ = cv X (ind X) (cv H g w) z := by rw [funext he]
      _ = _ := cv_outer _ _ _ _ _ _

end
end GC08Tools

namespace GC08Tools
open Finset
noncomputable section

def SieveHyp : Prop := (open scoped Classical in
∀ m u v : ℕ, 0 < m → v ≤ u → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
∀ X Y J : Finset ℤ, X.card = m → Y.card = u → J.card = v → J ⊆ Y →
let hit := fun x : ℕ =>
 (∀ a ∈ X, ∃ p ∈ P, (x:ℤ)+a = (p:ℤ)) ∧
 (∀ a ∈ Y, ∃ p ∈ E, (x:ℤ)+a = (p:ℤ)) ∧
 (∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ))
let S := @Finset.filter ℕ hit (fun _ => Classical.propDecidable _) (Finset.Icc 0 n)
(S.card:ℝ)*L^((3:ℝ)*m+((u:ℝ)+v)/2-ε) ≤ n)

theorem uniform (hGC : SieveHyp) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let Pz := P.image (fun x : ℕ => (x:ℤ))
let Ez := E.image (fun x : ℕ => (x:ℤ))
∀ a : Node, 0 < a.1.card → a.1.card + a.2.card ≤ d →
 ((subsetHits n Pz Ez a).card : ℝ)* L^(weight a.1.card a.2.card δ) ≤ n := by
  classical
  choose N hN using fun m u : ℕ => hGC (m+1) u 0 (Nat.succ_pos m) (Nat.zero_le u) δ hδ
  refine ⟨(range (d+1)).sup fun m => (range (d+1)).sup (N m), ?_⟩
  intro n hn hn0 he L I A B U P Q hp hpa hpq hq s hs hsQ E Pz Ez a h1 hd
  have hh : N (a.1.card-1) a.2.card ≤ n := by
    refine le_trans ?_ hn
    refine le_trans ?_ (Finset.le_sup (f := fun m => (range (d+1)).sup (N m))
      (show a.1.card-1 ∈ range (d+1) from mem_range.mpr (by omega)))
    exact Finset.le_sup (f := N (a.1.card-1)) (mem_range.mpr (by omega))
  have bound := hN (a.1.card-1) a.2.card n hh hn0 he P Q hp hpa hpq hq s hs hsQ
    a.1 a.2 ∅ (by omega) rfl rfl (empty_subset _)
  have hm : a.1.card - 1 + 1 = a.1.card := by omega
  simpa only [subsetHits, fits, Pz, Ez, E, U, A, B, I, L, weight, mem_image,
    hm, Nat.cast_zero, add_zero, notMem_empty, false_implies, implies_true, and_true,
    eq_comm] using bound

end
end GC08Tools

namespace GC08Tools
open Finset
noncomputable section

def sieveAt (P E : Finset ℤ) (n d : ℕ) (L ε : ℝ) : Prop :=
  ∀ a : Node, 0 < a.1.card → a.1.card + a.2.card ≤ d →
    ((subsetHits n P E a).card : ℝ) * L^(weight a.1.card a.2.card (ε/2)) ≤ n

def counted (S : Finset Node) (d c h : ℕ) : Prop :=
  ∀ m k : ℕ, (S.filter fun a => a.1.card = m ∧ a.2.card = k).card ≤
    (2*d)^(m+k) * c^(m-1) * h^k

end
end GC08Tools

open scoped Classical in
theorem GC08Tools.nat_image (P : Finset ℕ) :
    P.image (fun x => (x:ℤ)) = P.image (fun x : ℕ => (x:ℤ)) := by
  ext z
  simp [Finset.pure_def, eq_comm]

namespace GC08
open Filter

theorem scale {η : ℝ} (hη : 0 < η) :
    ∃ d N : ℕ, 10 ≤ d ∧ 64 ≤ η * (d:ℝ) ∧ ∀ n : ℕ, N ≤ n →
      let L := Real.log n
      1 ≤ L ∧ (8*(d:ℝ))^d ≤ L^((1:ℝ)/4) ∧
        (((d+1)^2*(2*d)^d*d^d:ℕ):ℝ) ≤ L^((1:ℝ)/4) := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((64:ℝ)/η)
  let d := max 10 k
  have hd : 10 ≤ d := le_max_left _ _
  have hηd : 64 ≤ η * (d:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp (hk.trans (Nat.cast_le.mpr (le_max_right _ _)))
  let a := (8*(d:ℝ))^d
  let b := (((d+1)^2*(2*d)^d*d^d:ℕ):ℝ)
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => (Real.log (n:ℝ)) ^ ((1:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ht.eventually (eventually_ge_atTop 1)).and
      ((ht'.eventually (eventually_ge_atTop a)).and (ht'.eventually (eventually_ge_atTop b))))
  exact ⟨d,N,hd,hηd,hN⟩

end GC08

namespace GC08
open Finset GC08Tools

private theorem weighted_sum {E : Finset ℕ} {fam : Finset (Finset ℕ)}
    (hs : ∀ W ∈ fam, W ⊆ E) (a : Finset ℕ → ℝ) (r : ℕ → ℝ) :
    ∑ x ∈ E, r x * (∑ W ∈ fam, if x ∈ W then a W else 0) =
      ∑ W ∈ fam, a W * ∑ x ∈ W, r x := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun W hW => ?_
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs W hW)]
  exact sum_congr rfl fun x _ => mul_comm _ _

private theorem packed_value {E : Finset ℕ} {fam : Finset (Finset ℕ)}
    (hs : ∀ W ∈ fam, W ⊆ E) (B : Finset ℕ) (a : Finset ℕ → ℝ) :
    ∑ W ∈ fam, a W * ((W ∩ B).card : ℝ) =
      ∑ x ∈ E ∩ B, ∑ W ∈ fam, if x ∈ W then a W else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun W hW => ?_
  have hi : E ∩ B ∩ W = W ∩ B := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs W hW h.1,h.2⟩,h.1⟩⟩
  rw [← sum_filter, filter_mem_eq_inter, hi, sum_const, nsmul_eq_mul, mul_comm]

private theorem two_terms {P E : Finset ℤ} {Z : Finset ℤ} {v u : ℤ → ℝ}
    {j k : ℤ} (hjk : j ≠ k)
    (ht : ∀ l : ℤ, (∀ p ∈ P, p+l ∈ E) → l = j ∨ l = k)
    (hu : ∀ z ∉ E, u z = 0) (hZ : Z.Nonempty) (hv : ∀ z ∈ Z, 0 < v z)
    (he : ∀ z, cv Z v (ind P) z = u z) :
    ∃ α β : ℝ, 0 < α + β ∧ ∀ z, u z = α * ind P (z-j) + β * ind P (z-k) := by
  have hs : Z ⊆ {j,k} := by
    intro l hl
    rw [mem_insert, mem_singleton]
    apply ht l
    intro p hp
    by_contra hn
    have hpos : 0 < cv Z v (ind P) (p+l) := by
      unfold cv
      refine sum_pos' (fun q hq => mul_nonneg (hv q hq).le ?_) ⟨l,hl,?_⟩
      · simp only [ind]
        split <;> norm_num
      · simpa only [add_sub_cancel_right, ind, ite_eq_left hp, mul_one] using hv l hl
    rw [he, hu _ hn] at hpos
    exact lt_irrefl _ hpos
  let g := fun x => if x ∈ Z then v x else 0
  have hp : ∑ x ∈ Z, v x = g j + g k := by
    calc
      _ = ∑ x ∈ Z, g x := sum_congr rfl fun x hx => (ite_eq_left hx).symm
      _ = ∑ x ∈ ({j,k} : Finset ℤ), g x := sum_subset hs fun x _ hx => ite_eq_right hx
      _ = _ := by rw [sum_insert (by simpa using hjk), sum_singleton]
  refine ⟨g j, g k, hp ▸ sum_pos hv hZ, ?_⟩
  intro z
  rw [← he]
  calc
    _ = ∑ x ∈ Z, g x * ind P (z-x) :=
      sum_congr rfl fun x hx => by simp only [g, ite_eq_left hx]
    _ = ∑ x ∈ ({j,k} : Finset ℤ), g x * ind P (z-x) :=
      sum_subset hs fun x _ hx => by simp only [g, ite_eq_right hx, zero_mul]
    _ = _ := by rw [sum_insert (by simpa using hjk), sum_singleton]

private theorem combo_zero {E X Y : Finset ℕ} (hX : X ⊆ E) (hY : Y ⊆ E)
    {w r : ℕ → ℝ} {α β δ : ℝ} (hzero : ∑ x ∈ E, r x * w x = 0)
    (he : ∀ x ∈ E, δ * w x =
      α * (if x ∈ X then 1 else 0) + β * (if x ∈ Y then 1 else 0)) :
    α * (∑ x ∈ X, r x) + β * (∑ x ∈ Y, r x) = 0 := by
  have aux (U : Finset ℕ) (hU : U ⊆ E) (γ : ℝ) :
      γ * (∑ x ∈ U, r x) = ∑ x ∈ E, r x * (γ * (if x ∈ U then 1 else 0)) := by
    simp only [mul_ite, mul_zero, mul_one]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hU, mul_sum]
    exact sum_congr rfl fun x _ => mul_comm _ _
  rw [aux X hX, aux Y hY, ← sum_add_distrib]
  calc
    _ = δ * (∑ x ∈ E, r x * w x) := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [← mul_add, ← he x hx, mul_left_comm]
    _ = 0 := by rw [hzero, mul_zero]

private theorem combo_pack {E X Y J : Finset ℕ} {fam : Finset (Finset ℕ)}
    {M : ℕ → ℕ → ℝ} {w y : ℕ → ℝ} {a : Finset ℕ → ℝ} {α β : ℝ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hXE : X ⊆ E) (hYE : Y ⊆ E)
    (hf : ∀ W, W.Nonempty → W ⊆ E → (∀ d ∈ J, ∑ x ∈ W, M d x = 0) → W ∈ fam)
    (ha : ∀ W ∈ fam, 0 ≤ a W)
    (hay : ∀ x, y x = ∑ W ∈ fam, if x ∈ W then a W else 0)
    (hw : ∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
    (hy : ∀ d ∈ J, ∑ x ∈ E, M d x * y x = 0)
    (hpos : 0 < α + β)
    (h1 : ∀ x ∈ E, 2 * w x =
      (if x ∈ X then 1 else 0) + (if x ∈ Y then 1 else 0))
    (h2 : ∀ x ∈ E, y x =
      α * (if x ∈ X then 1 else 0) + β * (if x ∈ Y then 1 else 0)) :
    ∃ b : Finset ℕ → ℝ, (∀ W ∈ fam, 0 ≤ b W) ∧
      ∀ x ∈ E, ∑ W ∈ fam, (if x ∈ W then b W else 0) = w x := by
  by_cases heq : α = β
  · subst β
    have hp : 0 < 2*α := by linarith
    refine ⟨fun W => a W * (2*α)⁻¹, fun W hW => mul_nonneg (ha W hW) (by positivity), ?_⟩
    intro x hx
    have he : y x = w x * (2*α) := by
      rw [h2 x hx, ← mul_add, ← h1 x hx]
      ring
    calc
      _ = (∑ W ∈ fam, if x ∈ W then a W else 0) * (2*α)⁻¹ := by
        rw [sum_mul]
        exact sum_congr rfl fun W _ => by rw [ite_mul, zero_mul]
      _ = w x := by rw [← hay, he, mul_inv_cancel_right₀ hp.ne']
  have h0 (d : ℕ) (hd : d ∈ J) :
      (∑ x ∈ X, M d x) = 0 ∧ (∑ x ∈ Y, M d x) = 0 := by
    have hs := combo_zero hXE hYE (α := 1) (β := 1) (δ := 2) (hw d hd)
      (fun x hx => by simpa only [one_mul] using h1 x hx)
    have ht := combo_zero hXE hYE (α := α) (β := β) (δ := 1) (hy d hd)
      (fun x hx => by simpa only [one_mul] using h2 x hx)
    have hx : (α-β) * (∑ x ∈ X, M d x) = 0 := by linarith [congrArg (β * ·) hs]
    have hx' := (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr heq)
    exact ⟨hx', by linarith⟩
  have hXF : X ∈ fam := hf X hX hXE fun d hd => (h0 d hd).1
  have hYF : Y ∈ fam := hf Y hY hYE fun d hd => (h0 d hd).2
  let u := fun (U W : Finset ℕ) => if W = U then (1:ℝ)/2 else 0
  have hu (U W : Finset ℕ) : 0 ≤ u U W := by unfold u; split <;> norm_num
  refine ⟨fun W => u X W + u Y W, fun W _ => add_nonneg (hu X W) (hu Y W), ?_⟩
  intro x hx
  have hu' (U : Finset ℕ) (hU : U ∈ fam) :
      (∑ W ∈ fam, if x ∈ W then u U W else 0) = (if x ∈ U then (1:ℝ) else 0)/2 := by
    rw [sum_eq_single_of_mem U hU]
    · simp only [u, ite_true, ite_div, zero_div]
    · intro W _ hn
      simp only [u, ite_eq_right hn, ite_self]
  simp only [ite_add_zero, sum_add_distrib, hu' X hXF, hu' Y hYF]
  linarith [h1 x hx]

theorem noSingle : (open scoped Classical in
∀ P E B J : Finset ℕ, P.Nonempty → ∀ M : ℕ → ℕ → ℝ,
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
let Pz := P.image (fun x : ℕ => (x:ℤ))
let Ez := E.image (fun x : ℕ => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
let pair := fun w : ℕ → ℝ =>
 ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
   ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
   ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)
∀ f t i : ℝ, opt E f t i → t < f →
 (∃ w, valid w ∧ val w = f ∧ pair w) →
∀ a : Finset ℕ → ℝ, (∀ W ∈ fam, 0 ≤ a W) →
let y := fun x : ℕ => ∑ W ∈ fam, if x ∈ W then a W else 0
(∃ Z : Finset ℤ, Z.Nonempty ∧ ∃ v : ℤ → ℝ, (∀ z ∈ Z, 0 < v z) ∧
  ∀ z : ℤ, GC08Tools.cv Z v (GC08Tools.ind Pz) z = ext y z) → False) := by
  classical
  intro P E B J hP M opt valid val legal fam Pz Ez ext tr pair f t i hopt htf hw a ha y he
  obtain ⟨w,hwv,hwf,j,k,hjk,hj,hk,ht,_,hp⟩ := hw
  obtain ⟨Z,hZ,v,hv,hve⟩ := he
  have hu (z : ℤ) (hz : z ∉ Ez) : ext y z = 0 := ite_eq_right hz
  obtain ⟨α,β,hpos,hαβ⟩ := two_terms hjk ht hu hZ hv hve
  let S := fun l : ℤ => E.filter fun x : ℕ => (x:ℤ)-l ∈ Pz
  have hS (l : ℤ) : S l ⊆ E := filter_subset _ _
  have hne (l : ℤ) (hl : tr l) : (S l).Nonempty := by
    obtain ⟨p,hp'⟩ := hP
    have hPz : (p:ℤ) ∈ Pz := mem_image_of_mem _ hp'
    obtain ⟨x,hx,heq⟩ := mem_image.mp (hl p hPz)
    change (x:ℤ) = (p:ℤ) + l at heq
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
    rwa [heq,add_sub_cancel_right]
  have hExt (u : ℕ → ℝ) (x : ℕ) (hx : x ∈ E) : ext u x = u x := by
    have hz : (x:ℤ) ∈ Ez := mem_image_of_mem _ hx
    simp only [ext, ite_eq_left hz, Int.toNat_natCast]
  have hInd (l : ℤ) (x : ℕ) (hx : x ∈ E) :
      ind Pz ((x:ℤ)-l) = if x ∈ S l then (1:ℝ) else 0 := by
    simp only [ind,S,mem_filter,hx,true_and]
  have h1 (x : ℕ) (hx : x ∈ E) : 2 * w x =
      (if x ∈ S j then 1 else 0) + (if x ∈ S k then 1 else 0) := by
    simpa only [hExt w x hx, hInd j x hx, hInd k x hx] using hp (x:ℤ)
  have h2 (x : ℕ) (hx : x ∈ E) : y x =
      α * (if x ∈ S j then 1 else 0) + β * (if x ∈ S k then 1 else 0) := by
    simpa only [hExt y x hx, hInd j x hx, hInd k x hx] using hαβ (x:ℤ)
  have hs (W : Finset ℕ) (hW : W ∈ fam) : W ⊆ E :=
    (mem_filter.mp hW).2.2.1
  have hf (W : Finset ℕ) (hn : W.Nonempty) (hwe : W ⊆ E)
      (hle : ∀ d ∈ J, ∑ x ∈ W, M d x = 0) : W ∈ fam :=
    mem_filter.mpr ⟨mem_powerset.mpr hwe, hn, hwe, hle⟩
  have hy (d : ℕ) (hd : d ∈ J) : ∑ x ∈ E, M d x * y x = 0 := by
    unfold y
    rw [weighted_sum hs a (M d)]
    exact sum_eq_zero fun W hW => mul_eq_zero_of_right _ ((mem_filter.mp hW).2.2.2 d hd)
  obtain ⟨b,hb,hbw⟩ := combo_pack (hne j hj) (hne k hk) (hS j) (hS k)
    hf ha (fun _ => rfl) hwv.2 hy hpos h1 h2
  have hcap (x : ℕ) (hx : x ∈ E) :
      (∑ W ∈ fam, if x ∈ W then b W else 0) ≤ 1 := by
    rw [hbw x hx]
    exact (hwv.1 x hx).2
  have hbound : ∑ W ∈ fam, b W * ((W ∩ B).card : ℝ) ≤ t :=
    hopt.2.2.2.1 b ⟨hb,hcap⟩
  apply htf.not_ge
  calc
    _ = ∑ x ∈ E ∩ B, w x := hwf.symm
    _ = ∑ x ∈ E ∩ B, ∑ W ∈ fam, if x ∈ W then b W else 0 :=
      sum_congr rfl fun x hx => (hbw x (mem_inter.mp hx).1).symm
    _ = ∑ W ∈ fam, b W * ((W ∩ B).card : ℝ) := (packed_value hs B b).symm
    _ ≤ t := hbound

end GC08

namespace GC08
open Finset
noncomputable section

def aug (j k : ℤ) (a : GR.Node) : Finset ℤ :=
  a.2 ∪ a.1.image (fun x => x+j) ∪ a.1.image (fun x => x+k)

def cost (j k : ℤ) (a : GR.Node) : ℝ :=
  6 * (a.1.card : ℝ) + (aug j k a).card

def q (j k : ℤ) (η L : ℝ) (a : GR.Node) : ℝ :=
  L ^ ((η/8 - 1/2) * cost j k a)

theorem aug_card (j k : ℤ) (a : GR.Node) :
    (aug j k a).card ≤ 2*a.1.card + a.2.card := by
  unfold aug
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add (card_union_le _ _) card_image_le).trans ?_
  exact (Nat.add_le_add_right (Nat.add_le_add_left card_image_le _) _).trans (by omega)

private theorem sum_union' (A B : Finset GR.Node) (f : GR.Node → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ A ∪ B, f a ≤ (∑ a ∈ A, f a) + ∑ a ∈ B, f a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hf a)

private theorem sum_biUnion' (A : Finset GR.Node) (F : GR.Node → Finset GR.Node)
    (f : GR.Node → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ b ∈ A.biUnion F, f b ≤ ∑ a ∈ A, ∑ b ∈ F a, f b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union' _ _ _ hf).trans (add_le_add (le_refl _) ih)

private theorem piece {S : Finset GR.Node} {f : GR.Node → ℝ} {w u : ℝ} {d : ℕ}
    (hw : 0 < w) (hu : 0 ≤ u) (hc : (S.card:ℝ) ≤ (d:ℝ) * w)
    (hb : ∀ a ∈ S, w * f a ≤ u) :
    ∑ a ∈ S, f a ≤ (d:ℝ)*u := by
  apply le_of_mul_le_mul_left _ hw
  calc
    _ = ∑ a ∈ S, w * f a := mul_sum _ _ _
    _ ≤ ∑ _a ∈ S, u := sum_le_sum hb
    _ = S.card * u := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((d:ℝ) * w) * u := mul_le_mul_of_nonneg_right hc hu
    _ = _ := by ring

private theorem two_kinds {j k : ℤ} {η L t s : ℝ} {a : GR.Node}
    {S U : Finset GR.Node} {d e c : ℕ}
    (he' : 2*η < 1) (hL : 1 ≤ L)
    (hc : (c:ℝ) ≤ L^s) (hs : S.card ≤ d*c) (hu : U.card ≤ e)
    (hg : s + (η/8 - 1/2) * t ≤ 0)
    (hb : ∀ b ∈ S, cost j k a ≤ cost j k b ∧ (b ∈ U ∨ cost j k a + t ≤ cost j k b)) :
    ∑ b ∈ S, q j k η L b ≤ ((e:ℝ) + d) * q j k η L a := by
  have hpos : 0 < L := lt_of_lt_of_le one_pos hL
  have hq : 0 ≤ q j k η L a := (Real.rpow_pos_of_pos hpos _).le
  have hneg : η/8 - 1/2 ≤ 0 := by linarith
  rw [← sum_filter_add_sum_filter_not S (fun b => b ∈ U), add_mul]
  apply add_le_add
  · refine piece one_pos hq ?_ ?_
    · rw [mul_one]
      exact Nat.cast_le.mpr ((card_le_card (fun b hb' => (mem_filter.mp hb').2)).trans hu)
    · intro b hb'
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hL
        (mul_le_mul_of_nonpos_left (hb b (mem_filter.mp hb').1).1 hneg)
  · refine piece (Real.rpow_pos_of_pos hpos s) hq ?_ ?_
    · refine le_trans (Nat.cast_le.mpr ((card_filter_le _ _).trans hs)) ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    · intro b hb'
      obtain ⟨hbs,hbu⟩ := mem_filter.mp hb'
      have h := mul_le_mul_of_nonpos_left ((hb b hbs).2.resolve_left hbu) hneg
      unfold q
      rw [← Real.rpow_add hpos]
      apply Real.rpow_le_rpow_of_exponent_le hL
      rw [mul_add] at h
      linarith

private theorem aug_x (j k x : ℤ) (a : GR.Node) :
    aug j k (insert x a.1, a.2) = insert (x+j) (insert (x+k) (aug j k a)) := by
  ext y
  simp only [aug, image_insert, mem_union, mem_insert]
  tauto

private theorem aug_y (j k y : ℤ) (a : GR.Node) :
    aug j k (a.1, insert y a.2) = insert y (aug j k a) := by
  ext z
  simp only [aug, mem_union, mem_insert]
  tauto

private theorem step_x {j k : ℤ} {η L : ℝ} {C : Finset ℤ}
    {F : GR.Node → Finset ℤ} {d : ℕ} {a : GR.Node}
    (hjk : j ≠ k) (he' : 2*η < 1) (hL : 1 ≤ L)
    (hc : (C.card:ℝ) ≤ L^((4:ℝ)-η)) (hf : (F a).card ≤ d)
    (ha : a.1.card + a.2.card ≤ d) :
    ∑ b ∈ GR.nextX C F a, q j k η L b ≤ ((↑(4*d:ℕ):ℝ) + d) * q j k η L a := by
  let U := aug j k a
  let exc := fun i : ℤ => U.image fun y => (insert (y-i) a.1, a.2)
  have hu : U.card ≤ 2*d := (aug_card j k a).trans (by omega)
  have hsize (i : ℤ) : (exc i).card ≤ 2*d := card_image_le.trans hu
  refine two_kinds (U := exc j ∪ exc k) (t := 8) he' hL hc ?_ ?_ ?_ ?_
  · unfold GR.nextX
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [card_product]
    exact Nat.mul_le_mul_right _ hf
  · exact (card_union_le _ _).trans ((Nat.add_le_add (hsize j) (hsize k)).trans (by omega))
  · linarith
  · intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    let x := z.1-z.2
    have hx : x ∉ a.1 := (mem_filter.mp hz).2
    change cost j k a ≤ cost j k (insert x a.1, a.2) ∧
      ((insert x a.1, a.2) ∈ exc j ∪ exc k ∨ cost j k a + 8 ≤ cost j k (insert x a.1, a.2))
    constructor
    · have hu' : U.card ≤ (aug j k (insert x a.1, a.2)).card := by
        rw [aug_x]
        exact card_le_card (fun _ h => mem_insert_of_mem (mem_insert_of_mem h))
      unfold cost
      rw [show (insert x a.1, a.2).1 = insert x a.1 from rfl, card_insert_of_notMem hx]
      rw [Nat.cast_add, Nat.cast_one]
      have hu'' : (aug j k a).card ≤ (↑(aug j k (insert x a.1, a.2)).card : ℝ) :=
        Nat.cast_le.mpr hu'
      linarith
    · have mem (i : ℤ) (hi : x+i ∈ U) : (insert x a.1, a.2) ∈ exc i := by
        exact mem_image.mpr ⟨x+i,hi,by simp⟩
      by_cases h₁ : x+j ∈ U
      · exact .inl (mem_union_left _ (mem j h₁))
      by_cases h₂ : x+k ∈ U
      · exact .inl (mem_union_right _ (mem k h₂))
      right
      have h₃ : x+j ∉ insert (x+k) (aug j k a) := by
        exact fun h => (mem_insert.mp h).elim (fun h => hjk (add_left_cancel h)) h₁
      unfold cost
      rw [aug_x,card_insert_of_notMem h₃,card_insert_of_notMem h₂]
      simp only [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
      linarith

private theorem step_y {j k : ℤ} {η L : ℝ} {H : Finset ℤ}
    {F : GR.Node → Finset ℤ} {d : ℕ} {a : GR.Node}
    (he : 0 < η) (he' : 2*η < 1) (hL : 1 ≤ L)
    (hh : (H.card:ℝ) ≤ L^((1:ℝ)/2-η)) (hf : (F a).card ≤ d)
    (ha : a.1.card + a.2.card ≤ d) :
    ∑ b ∈ GR.nextY H F a, q j k η L b ≤ ((↑(2*d:ℕ):ℝ) + d) * q j k η L a := by
  let U := aug j k a
  let exc := U.image fun y => (a.1, insert y a.2)
  refine two_kinds (U := exc) (t := 1) he' hL hh ?_ ?_ ?_ ?_
  · unfold GR.nextY
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [card_product]
    exact Nat.mul_le_mul_right _ hf
  · exact card_image_le.trans ((aug_card j k a).trans (by omega))
  · linarith
  · intro b hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp hb
    let y := z.1-z.2
    change cost j k a ≤ cost j k (a.1, insert y a.2) ∧
      ((a.1, insert y a.2) ∈ exc ∨ cost j k a + 1 ≤ cost j k (a.1, insert y a.2))
    constructor
    · unfold cost
      rw [aug_y]
      exact add_le_add (le_refl _) (Nat.cast_le.mpr (card_le_card fun _ h => mem_insert_of_mem h))
    · by_cases h : y ∈ U
      · exact .inl (mem_image_of_mem _ h)
      right
      unfold cost
      rw [aug_y, card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (add_assoc _ _ _)

theorem weighted {j k : ℤ} {η L : ℝ} {C H : Finset ℤ} {F : GR.Node → Finset ℤ}
    {d n : ℕ} (hjk : j ≠ k) (he : 0 < η) (he' : 2*η < 1) (hL : 1 ≤ L)
    (hc : (C.card:ℝ) ≤ L^((4:ℝ)-η)) (hh : (H.card:ℝ) ≤ L^((1:ℝ)/2-η))
    (hf : ∀ a, (F a).card ≤ d) (hn : n ≤ d) :
    ∑ a ∈ GR.reach C H F n, q j k η L a ≤ (8*(d:ℝ))^n := by
  have hq (a : GR.Node) : 0 ≤ q j k η L a :=
    (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hL) _).le
  induction n with
  | zero =>
    rw [GR.reach, sum_singleton, pow_zero]
    have hn' : η/8 - 1/2 ≤ 0 := by linarith
    unfold q
    exact Real.rpow_le_one_of_one_le_of_nonpos hL
      (mul_nonpos_of_nonpos_of_nonneg hn' (by unfold cost; positivity))
  | succ n ih =>
    rw [GR.reach, pow_succ']
    refine (sum_biUnion' _ _ _ hq).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    have hs : a.1.card+a.2.card ≤ d := (GR.size_zero C H F n a ha).2.le.trans hn
    refine (sum_union' _ _ _ hq).trans ?_
    refine (add_le_add (step_x hjk he' hL hc (hf a) hs)
      (step_y he he' hL hh (hf a) hs)).trans ?_
    push_cast
    exact le_of_eq (by ring)

end
end GC08

namespace GC08
open Finset GC08Tools
noncomputable section

private theorem hit_aug {j k p : ℤ} {P E : Finset ℤ} {a : GR.Node}
    (hj : ∀ z ∈ P, z+j ∈ E) (hk : ∀ z ∈ P, z+k ∈ E) (h : fits P E p a) :
    fits P E p (a.1,aug j k a) := by
  refine ⟨h.1,?_⟩
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · rcases mem_union.mp hx with hx | hx
    · exact h.2 _ hx
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      rw [← add_assoc]
      exact hj _ (h.1 z hz)
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [← add_assoc]
    exact hk _ (h.1 z hz)

private theorem weighted_hit {d n : ℕ} {η L : ℝ} {Pz Ez : Finset ℤ}
    (j k : ℤ) (hη : 0 < η) (hL : 1 ≤ L) (hsize : 64 ≤ η * (d:ℝ))
    (hsv : sieveAt Pz Ez n (3*d) L (1/4))
    (a : GR.Node) (ha : 0 ∈ a.1) (hd : a.1.card+a.2.card = d) :
    ((subsetHits n Pz Ez (a.1,aug j k a)).card:ℝ) * L ^ ((7:ℝ)+1/4) ≤
      (n:ℝ) * q j k η L a := by
  have h1 : 0 < a.1.card := card_pos.mpr ⟨0,ha⟩
  have h2 : a.1.card + (aug j k a).card ≤ 3*d := by
    have := aug_card j k a
    omega
  have h3 : a.2.card ≤ (aug j k a).card :=
    card_le_card (fun _ hx => mem_union_left _ (mem_union_left _ hx))
  have hcost : (d:ℝ) ≤ cost j k a := by
    unfold cost
    exact_mod_cast (show d ≤ 6*a.1.card + (aug j k a).card from by omega)
  have hpay : 64 ≤ η * cost j k a :=
    hsize.trans (mul_le_mul_of_nonneg_left hcost hη.le)
  have hpos := zero_lt_one.trans_le hL
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hsv (a.1,aug j k a) h1 h2)
    (show 0 ≤ q j k η L a from (Real.rpow_pos_of_pos hpos _).le))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold q
  rw [← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le hL
  change (7:ℝ)+1/4 ≤ weight a.1.card (aug j k a).card ((1/4)/2) +
    (η/8 - 1/2)*cost j k a
  unfold weight cost
  unfold cost at hpay
  linarith

theorem longCase {d n : ℕ} {η L : ℝ} {P : Finset ℕ} {Pz Ez C H : Finset ℤ}
    {j k : ℤ} {F : GR.Node → Finset ℤ}
    (hd : 10 ≤ d) (hη : 0 < η) (hη' : 2*η<1) (hL : 1 ≤ L)
    (hsize : 64 ≤ η * (d:ℝ)) (hscale : (8*(d:ℝ))^d ≤ L^((1:ℝ)/4))
    (hsv : GC08Tools.sieveAt Pz Ez n (3*d) L (1/4))
    (hu : ∀ x ∈ P, x ≤ n) (hjk : j ≠ k) (hj : ∀ p ∈ Pz, p+j ∈ Ez)
    (hk : ∀ p ∈ Pz, p+k ∈ Ez)
    (hc : (C.card:ℝ) ≤ L^((4:ℝ)-η)) (hh : (H.card:ℝ) ≤ L^((1:ℝ)/2-η))
    (hf : ∀ a, (F a).card ≤ d)
    (hcov : ∀ x ∈ P, ∃ a ∈ GR.reach C H F (d-1), GC08Tools.fits Pz Ez (x:ℤ) a ∧
      0 ∈ a.1 ∧ a.1.card+a.2.card=d) :
    (P.card:ℝ)*L^((7:ℝ)) ≤ n := by
  classical
  let S := GR.reach C H F (d-1)
  let T := fun a : GR.Node => subsetHits n Pz Ez (a.1,aug j k a)
  have hsub : P ⊆ S.biUnion T := by
    intro x hx
    obtain ⟨a,ha,hfit,_,_⟩ := hcov x hx
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _,hu x hx⟩,hit_aug hj hk hfit⟩⟩
  have each (a : GR.Node) (ha : a ∈ S) :
      ((T a).card:ℝ)*L^((7:ℝ)+1/4) ≤ (n:ℝ)*q j k η L a := by
    obtain ⟨h0,hcard⟩ := GR.size_zero C H F (d-1) a ha
    exact weighted_hit j k hη hL hsize hsv a h0 (by omega)
  have hq : ∑ a ∈ S, q j k η L a ≤ L^((1:ℝ)/4) := by
    have hd' : (10:ℝ) ≤ d := by exact_mod_cast hd
    refine (weighted hjk hη hη' hL hc hh hf (Nat.sub_le d 1)).trans ?_
    exact (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 8*d) (Nat.sub_le d 1)).trans hscale
  have hpos := zero_lt_one.trans_le hL
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos ((1:ℝ)/4))
  calc
    _ = (P.card:ℝ) * L^((7:ℝ)+1/4) := by rw [mul_assoc, Real.rpow_add hpos]
    _ ≤ ((∑ a ∈ S, (T a).card : ℕ):ℝ) * L^((7:ℝ)+1/4) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le))
        (Real.rpow_pos_of_pos hpos _).le
    _ = ∑ a ∈ S, ((T a).card:ℝ)*L^((7:ℝ)+1/4) := by rw [Nat.cast_sum, sum_mul]
    _ ≤ ∑ a ∈ S, (n:ℝ)*q j k η L a := sum_le_sum each
    _ = (n:ℝ) * ∑ a ∈ S, q j k η L a := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)

end
end GC08

namespace GC08
open Finset GC08Tools
noncomputable section

private def broad (j k : ℤ) (a : Node) : Node :=
  (a.1, a.2 ∪ a.1.image (fun x => x+j) ∪ a.1.image (fun x => x+k))

private theorem broad_card {j k : ℤ} (a : Node) (hjk : j ≠ k) :
    a.2.card ≤ (broad j k a).2.card ∧
    (broad j k a).2.card ≤ a.2.card + 2*a.1.card ∧
    (1 < a.1.card → 3 ≤ (broad j k a).2.card) := by
  refine ⟨card_le_card (fun x hx => mem_union_left _ (mem_union_left _ hx)), ?_, ?_⟩
  · refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add (card_union_le _ _) card_image_le).trans ?_
    exact (Nat.add_le_add_right (Nat.add_le_add_left card_image_le _) _).trans (by omega)
  · intro h
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
    have hj (z : ℤ) (hz : z ∈ a.1) : z+j ∈ (broad j k a).2 :=
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hz))
    have hk (z : ℤ) (hz : z ∈ a.1) : z+k ∈ (broad j k a).2 :=
      mem_union_right _ (mem_image_of_mem _ hz)
    have aux (z : ℤ) (hz : z ∈ (broad j k a).2) (h1 : x+j ≠ z) (h2 : x+k ≠ z) :
        3 ≤ (broad j k a).2.card := by
      have hs : ({x+j,x+k,z} : Finset ℤ) ⊆ (broad j k a).2 := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hj _ hx,hk _ hx,hz⟩
      exact (card_triple_eq_three_iff.mpr ⟨by omega,h1,h2⟩).symm.le.trans (card_le_card hs)
    by_cases ht : x+k = y+j
    · exact aux _ (hk _ hy) (by omega) (by omega)
    · exact aux _ (hj _ hy) (by omega) ht

private theorem broad_fits {j k p : ℤ} {P E : Finset ℤ} {a : Node}
    (hj : ∀ z ∈ P, z+j ∈ E) (hk : ∀ z ∈ P, z+k ∈ E) (ha : fits P E p a) :
    fits P E p (broad j k a) := by
  refine ⟨ha.1,?_⟩
  intro x hx
  rcases mem_union.mp hx with h | h
  · rcases mem_union.mp h with h | h
    · exact ha.2 _ h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      rw [← add_assoc]
      exact hj _ (ha.1 z hz)
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rw [← add_assoc]
    exact hk _ (ha.1 z hz)

private theorem leaf_count {d c h : ℕ} {S : Finset Node} (hd : 0 < d)
    (hc : c ≤ d) (hh : h ≤ d) (hs : counted S d c h)
    (ht : ∀ a ∈ S, a.1.card + a.2.card ≤ d) :
    S.card ≤ (d+1)^2*(2*d)^d*d^d := by
  classical
  let D := range (d+1) ×ˢ range (d+1)
  let F := fun t : ℕ × ℕ => S.filter fun a => a.1.card = t.1 ∧ a.2.card = t.2
  have hsub : S ⊆ D.biUnion F := by
    intro a ha
    have := ht a ha
    exact mem_biUnion.mpr ⟨(a.1.card,a.2.card),mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,
      mem_filter.mpr ⟨ha,rfl,rfl⟩⟩
  have hF (t : ℕ × ℕ) : (F t).card ≤ (2*d)^d*d^d := by
    by_cases hn : (F t).Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨hsa,ha1,ha2⟩ := mem_filter.mp ha
      have hsum : t.1+t.2 ≤ d := by rw [← ha1,← ha2]; exact ht a hsa
      apply (hs t.1 t.2).trans
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hsum) ?_
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (Nat.pow_le_pow_left hh _)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hd (by omega)
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
      exact Nat.zero_le _
  calc
    S.card ≤ ∑ t ∈ D, (F t).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _t ∈ D, (2*d)^d*d^d := sum_le_sum fun t _ => hF t
    _ = (d+1)^2*(2*d)^d*d^d := by
      rw [sum_const,smul_eq_mul,show D.card = (d+1)^2 by simp [D,sq],mul_assoc]

private theorem bounded_union {α : Type} (D : Finset α) (f : α → Finset ℕ)
    {M W : ℝ} (hm : 0 ≤ M) (hw : 0 ≤ W)
    (h : ∀ i ∈ D, ((f i).card:ℝ) * ((D.card:ℝ) * W) ≤ M) :
    ((D.biUnion f).card:ℝ) * W ≤ M := by
  by_cases hd : D.Nonempty
  · have hpos : (0:ℝ) < D.card := by exact_mod_cast (card_pos.mpr hd)
    apply le_of_mul_le_mul_left _ hpos
    calc
      (D.card:ℝ) * (((D.biUnion f).card:ℝ) * W)
          = ((D.biUnion f).card:ℝ) * ((D.card:ℝ)*W) := by ring
      _ ≤ ((∑ i ∈ D, (f i).card : ℕ):ℝ) * ((D.card:ℝ)*W) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (mul_nonneg hpos.le hw)
      _ = ∑ i ∈ D, ((f i).card:ℝ) * ((D.card:ℝ)*W) := by rw [Nat.cast_sum, sum_mul]
      _ ≤ ∑ _i ∈ D, M := sum_le_sum h
      _ = D.card * M := by rw [sum_const, nsmul_eq_mul]
  · rw [not_nonempty_iff_eq_empty.mp hd]
    simpa using hm


set_option maxHeartbeats 600000 in
theorem boundedCase {d n : ℕ} {L : ℝ} {P : Finset ℕ} {Pz Ez C H : Finset ℤ}
    {j k : ℤ} {w f g : ℤ → ℝ}
    (hd : 10 ≤ d) (hL : 1 ≤ L)
    (hscale : (((d+1)^2*(2*d)^d*d^d:ℕ):ℝ) ≤ L^((1:ℝ)/4))
    (hsv : sieveAt Pz Ez n (3*d) L (1/4))
    (hP : P.Nonempty) (hu : ∀ x ∈ P, x ≤ n) (hPz : Pz = P.image (fun x : ℕ => (x:ℤ)))
    (hdis : Disjoint Pz Ez) (hjk : j ≠ k) (hj : ∀ p ∈ Pz, p+j ∈ Ez)
    (hk : ∀ p ∈ Pz, p+k ∈ Ez) (hw : ∀ z ∈ Ez, 0 ≤ w z) (hw0 : ∀ z ∉ Ez, w z = 0)
    (hno : ¬∃ Z : Finset ℤ, Z.Nonempty ∧ ∃ v : ℤ → ℝ, (∀ z ∈ Z, 0 < v z) ∧
      ∀ z, cv Z v (ind Pz) z = w z)
    (hC : C.Nonempty) (hH : H.Nonempty) (hc : C.card ≤ d) (hh : H.card ≤ d)
    (hf : ∀ j ∈ C, f j ≠ 0) (hg : ∀ j ∈ H, g j ≠ 0)
    (he : ∀ z, cv C f (ind Pz) z = cv H g w z) :
    (P.card:ℝ)*L^((7:ℝ)) ≤ n := by
  classical
  have hPzne : Pz.Nonempty := by rw [hPz]; exact hP.image _
  obtain ⟨S,hS,hcov,hcnt⟩ := Conjectures.TriangleLogSaving.Gr01
    Pz Ez C H hPzne hdis hC hH f g w hf hg hw hw0 he d (by omega)
  have hsize : (S.card : ℝ) ≤ L ^ ((1:ℝ)/4) :=
    (Nat.cast_le.mpr (leaf_count (by omega : 0 < d) hc hh hcnt
      (fun a ha => (hS a ha).2.2.1))).trans hscale
  let F := fun a : Node => subsetHits n Pz Ez (broad j k a)
  have hsub : P ⊆ S.biUnion F := by
    intro x hx
    have hxz : (x:ℤ) ∈ Pz := by rw [hPz]; exact mem_image_of_mem _ hx
    obtain ⟨a,ha,ha1,ha2⟩ := hcov _ hxz
    refine mem_biUnion.mpr ⟨a,ha,?_⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hu x hx⟩,?_⟩
    exact broad_fits hj hk (show fits Pz Ez (x:ℤ) a from ⟨ha1,ha2⟩)
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hW := (Real.rpow_pos_of_pos hpos (7:ℝ)).le
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hW).trans
  apply bounded_union S F (by positivity) hW
  intro a ha
  obtain ⟨hx,_,hle,hclose⟩ := hS a ha
  have hx' : 0 < a.1.card := card_pos.mpr ⟨0,hx⟩
  have hshort (h : a.1.card+a.2.card < d) : a.1.card ≠ 1 := by
    intro h1
    obtain ⟨Z,_,hz,v,hv,heq⟩ := switchCert hC hH hf hg hw0 he hx (hclose h)
    refine hno ⟨Z,hz,v,hv,?_⟩
    obtain ⟨y,hy⟩ := card_eq_one.mp h1
    rw [hy,mem_singleton] at hx
    rw [hy,← hx] at heq
    intro z
    simpa only [cv,ind,sum_singleton,mem_singleton,ite_true,one_mul,sub_zero] using heq z
  obtain ⟨hlo,hup,hmany⟩ := broad_card a hjk
  have hbudget : 15 ≤ 6*a.1.card + (broad j k a).2.card := by
    by_cases h : 1 < a.1.card
    · have := hmany h
      omega
    · have : d ≤ a.1.card+a.2.card := le_of_not_gt fun hlt => hshort hlt (by omega)
      omega
  have hbound := hsv (broad j k a) hx' (show a.1.card + (broad j k a).2.card ≤ 3*d by omega)
  apply le_trans _ hbound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right hsize hW).trans
  rw [← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le hL
  have hbudget' : (15:ℝ) ≤ 6*(a.1.card:ℝ) + (broad j k a).2.card := by
    exact_mod_cast hbudget
  change (1:ℝ)/4 + 7 ≤ weight a.1.card (broad j k a).2.card ((1/4)/2)
  unfold weight
  linarith

end
end GC08

/- The repository's CONTRIBUTING.md allows cross-problem use of verified modules.
   We use GR.test, GR.step and GR.cover from Conjectures.TriangleLogSaving.Gr01.
   Here the absence of a bounded certificate excludes every short rooted leaf,
   retaining membership in the last reach set for the weighted estimate. -/
namespace GC08
open GC08Tools Finset
noncomputable section

private theorem cut_tests (C H : Finset ℤ) (f g : ℤ → ℝ) (d : ℕ) :
    ∃ F : GR.Node → Finset ℤ, (∀ a, (F a).card ≤ d) ∧
      ∀ a : GR.Node, a.2.card < d → ∀ v : ℤ → ℝ, (∀ j ∉ a.2, v j = 0) →
        (∀ z ∈ F a, cv C f (ind a.1) z = cv H g v z) →
        ∀ z, cv C f (ind a.1) z = cv H g v z := by
  suffices h : ∀ a : GR.Node, ∃ T : Finset ℤ, T.card ≤ d ∧
      (a.2.card < d → ∀ v : ℤ → ℝ, (∀ j ∉ a.2, v j = 0) →
        (∀ z ∈ T, cv C f (ind a.1) z = cv H g v z) →
        ∀ z, cv C f (ind a.1) z = cv H g v z) by
    choose F hsize htest using h
    exact ⟨F,hsize,htest⟩
  intro a
  by_cases h : a.2.card < d
  · obtain ⟨T,ht,htest⟩ := GR.test H a.2 g (cv C f (ind a.1))
    exact ⟨T,ht.trans h,fun _ => htest⟩
  · exact ⟨∅,by simp,fun h' => (h h').elim⟩

theorem branches {P E C H : Finset ℤ} {f g w : ℤ → ℝ} {d : ℕ}
    (hd : 0 < d) (hdis : Disjoint P E) (hC : C.Nonempty) (hH : H.Nonempty)
    (hf : ∀ j ∈ C, f j ≠ 0) (hg : ∀ j ∈ H, g j ≠ 0)
    (hw : ∀ z ∈ E, 0 ≤ w z) (hw0 : ∀ z ∉ E, w z = 0)
    (he : ∀ z, cv C f (ind P) z = cv H g w z) :
    (∃ F : GR.Node → Finset ℤ, (∀ a, (F a).card ≤ d) ∧
      ∀ x ∈ P, ∃ a ∈ GR.reach C H F (d-1), GC08Tools.fits P E x a ∧
        0 ∈ a.1 ∧ a.1.card+a.2.card=d) ∨
    (∃ Z X : Finset ℤ, Z.Nonempty ∧ X.Nonempty ∧ Z.card ≤ d ∧ X.card ≤ d ∧
      ∃ v : ℤ → ℝ, (∀ j ∈ Z, 0 < v j) ∧
        ∀ z, cv Z v (ind P) z = cv X (ind X) w z) := by
  classical
  apply or_iff_not_imp_right.mpr
  intro hno
  obtain ⟨F,hF,htest⟩ := cut_tests C H f g d
  refine ⟨F,hF,?_⟩
  have grow : ∀ x ∈ P, ∀ a : GR.Node, GR.fits P E x a → a.1.card + a.2.card < d →
      0 ∉ a.1 ∨ ∃ b ∈ GR.nextX C F a ∪ GR.nextY H F a, GR.fits P E x b := by
    intro x _ a ha hs
    by_cases h0 : 0 ∈ a.1
    · right
      apply Or.resolve_left (GR.step P E C H f g w hw hw0 he F x a ha)
      rintro ⟨v,hv,hv0,hvtest⟩
      have hcl : closed C H f g a.1 a.2 :=
        ⟨v,hv,hv0,htest a (by omega) v hv0 hvtest⟩
      obtain ⟨Z,hsub,hz,hv'⟩ := switchCert hC hH hf hg hw0 he h0 hcl
      exact hno ⟨Z,a.1,hz,⟨0,h0⟩,(card_le_card hsub).trans (by omega),by omega,hv'⟩
    · exact .inl h0
  obtain ⟨S,hS,hcov,hreach⟩ := GR.cover P E C H F d hd hdis (fun a => 0 ∉ a.1) grow
  intro x hx
  obtain ⟨a,ha,hfit⟩ := hcov x hx
  obtain ⟨h0,_,hle,hlt⟩ := hS a ha
  have heq := hle.antisymm (le_of_not_gt fun h => hlt h h0)
  have hr := (mem_filter.mp (hreach a.1.card a.2.card (mem_filter.mpr ⟨ha,rfl,rfl⟩))).1
  rw [heq] at hr
  exact ⟨a,hr,hfit,h0,heq⟩

end
end GC08

theorem Conjectures.TriangleLogSaving.Gc08 : (open scoped Classical in
∀ η : ℝ, 0 < η → 2*η < 1 → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let cert := fun (w : ℕ → ℝ) (a b : ℝ) =>
 ∃ C H : Finset ℤ, C.Nonempty ∧ H.Nonempty ∧ (C.card:ℝ) ≤ a ∧ (H.card:ℝ) ≤ b ∧
 ∃ f g : ℤ → ℝ, (∀ j ∈ C, f j ≠ 0) ∧ (∀ j ∈ H, g j ≠ 0) ∧
 ∀ z : ℤ, cv C f (ind Pz) z = cv H g (ext w) z
let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
let pair := fun w : ℕ → ℝ =>
 ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
   ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
   ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)
(n:ℝ) < P.card * L^((7:ℝ)-ε) →
∀ f t i : ℝ, opt E f t i → t < f →
 (∃ w, valid w ∧ val w = f ∧ pair w) →
∀ a : Finset ℕ → ℝ, (∀ W ∈ fam, 0 ≤ a W) → (∃ W ∈ fam, 0 < a W) →
let y := fun x : ℕ => ∑ W ∈ fam, if x ∈ W then a W else 0
¬ cert y (L^((4:ℝ)-η)) (L^((1:ℝ)/2-η))) := by
  classical
  intro η hη hη' ε hε
  obtain ⟨d,N,hd,hsize,hN⟩ := GC08.scale hη
  obtain ⟨M₀,hM⟩ := GC08Tools.uniform Conjectures.TriangleLogSaving.Gc07 (3*d)
    (by norm_num : 0 < (1:ℝ)/4/2)
  refine ⟨max N M₀, ?_⟩
  intro n hn h0 hn' L I A B U P Q hP hA hB hQ s hs ht E M J opt valid val legal fam cv ind
  rw [GC08Tools.nat_image P, GC08Tools.nat_image E]
  intro Pz Ez ext cert tr pair hlarge f t i hopt htf hw a ha _ y hy
  obtain ⟨C,H,hC,hH,hc,hh,F,G,hF,hG,he⟩ := hy
  obtain ⟨hL,hscale,hscale'⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hsi : GC08Tools.sieveAt Pz Ez n (3*d) L (1/4) :=
    hM n (le_trans (le_max_right _ _) hn) h0 hn' P Q hP hA hB hQ s hs ht
  have hdis : Disjoint Pz Ez := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp hz'
    have heq : x = p := Int.ofNat_inj.mp hxp
    subst x
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hp))))
  have hno : ¬∃ Z : Finset ℤ, Z.Nonempty ∧ ∃ v : ℤ → ℝ, (∀ z ∈ Z, 0 < v z) ∧
      ∀ z, cv Z v (ind Pz) z = ext y z :=
    GC08.noSingle P E B J hP M f t i hopt htf hw a ha
  have hu : ∀ x ∈ P, x ≤ n := by
    intro x hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hA hx)).1).1).2
  have hw' : ∀ z ∈ Ez, 0 ≤ ext y z := by
    intro z hz
    rw [show ext y z = y z.toNat by simp only [ext, ite_eq_left hz]]
    exact Finset.sum_nonneg (fun W hW => ite_nonneg (ha W hW) le_rfl)
  have hw0 : ∀ z ∉ Ez, ext y z = 0 := fun z hz => ite_eq_right hz
  obtain ⟨_,_,_,j,k,hjk,hj,hk,_⟩ := hw
  apply not_le.mpr hlarge
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (show (7:ℝ)-ε ≤ 7 by linarith))
    (Nat.cast_nonneg P.card))
  rcases GC08.branches (d := d) (by omega) hdis hC hH hF hG hw' hw0 he with
    ⟨Φ,hΦ,hcov⟩ | ⟨Z,X,hZ,hX,hz,hx,v,hv,hve⟩
  · refine GC08.longCase hd hη hη' hL hsize hscale hsi hu hjk hj hk hc hh hΦ ?_
    exact fun x hx => hcov x (Finset.mem_image_of_mem (fun u : ℕ => (u:ℤ)) hx)
  · exact GC08.boundedCase hd hL hscale' hsi hP hu rfl hdis hjk hj hk hw' hw0
      hno hZ hX hz hx (fun z hz => (hv z hz).ne')
      (fun z hz => by simp [GC08Tools.ind, hz]) hve
