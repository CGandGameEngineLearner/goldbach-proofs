import Conjectures.TriangleLogSaving.Gr01
import Conjectures.TriangleLogSaving.Gc07
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GR02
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
end GR02

namespace GR02
open Real Filter

private theorem scale_factor {η ε L : ℝ} {b d m k c h : ℕ}
    (hL : 1 ≤ L) (hd : 1 ≤ (d : ℝ)) (hs : (b:ℝ) + 1 ≤ η * ((d:ℝ)-1))
    (hm : 0 < m) (hmk : m+k ≤ d)
    (he : (m+k=d ∧ (c:ℝ) ≤ L^((3:ℝ)-η) ∧ (h:ℝ) ≤ L^((1:ℝ)/2-η)) ∨
      (b < 6*m+k ∧ c ≤ d ∧ h ≤ d)) :
    ∃ e : ℝ, (c:ℝ)^(m-1) * (h:ℝ)^k ≤ (d:ℝ)^d * L^e ∧
      ε/2 + e + target b ε ≤ weight m k (ε/2) := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  rcases he with ⟨heq,hc,hh⟩ | ⟨hb,hc,hh⟩
  · refine ⟨(3-η)*((m-1:ℕ):ℝ) + (1/2-η)*(k:ℝ), ?_, ?_⟩
    · rw [Real.rpow_add hpos, Real.rpow_mul_natCast hpos.le, Real.rpow_mul_natCast hpos.le]
      apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd))
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc _)
        (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (by positivity)
    · have hd' : (d:ℝ) = (m:ℝ)+k := by exact_mod_cast heq.symm
      rw [hd'] at hs
      rw [Nat.cast_sub hm, Nat.cast_one]
      unfold target weight
      linarith [show (0:ℝ) ≤ b by positivity]
  · refine ⟨0, ?_, ?_⟩
    · rw [Real.rpow_zero, mul_one]
      have hcd : (c:ℝ) ≤ d := by exact_mod_cast hc
      have hhd : (h:ℝ) ≤ d := by exact_mod_cast hh
      calc
        _ ≤ (d:ℝ)^(m-1) * (d:ℝ)^k :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hcd _)
            (pow_le_pow_left₀ (by positivity) hhd _) (by positivity) (by positivity)
        _ = (d:ℝ)^(m-1+k) := (pow_add _ _ _).symm
        _ ≤ (d:ℝ)^d := pow_le_pow_right₀ hd (by omega)
    · have hbk : (b:ℝ)+1 ≤ 6*(m:ℝ)+k := by exact_mod_cast hb
      unfold target weight
      linarith

theorem scales {η ε : ℝ} (hη : 0 < η) (hη' : 2*η < 1) (hε : 0 < ε) (b : ℕ) :
    ∃ d N : ℕ, b < d ∧ ∀ n : ℕ, N ≤ n →
    let L := Real.log n
    1 ≤ L ∧ ∀ m k c h : ℕ, 0 < m → m+k ≤ d →
      ((m+k=d ∧ (c:ℝ) ≤ L^((3:ℝ)-η) ∧ (h:ℝ) ≤ L^((1:ℝ)/2-η)) ∨
        (b < 6*m+k ∧ c ≤ d ∧ h ≤ d)) →
      (((d+1)^2 * ((2*d)^(m+k) * c^(m-1) * h^k) : ℕ):ℝ) * L^(target b ε) ≤
        L^(weight m k (ε/2)) := by
  obtain ⟨d, hd⟩ := exists_nat_ge (((b:ℝ)+2)/η)
  have hd0 : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hd
  have hdN : 0 < d := by exact_mod_cast hd0
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hdN
  have hs : (b:ℝ) + 1 ≤ η * ((d:ℝ)-1) := by
    linarith [(div_le_iff₀ hη).mp hd]
  have hbd : b < d := by
    have h : (b:ℝ) < d := by
      linarith [mul_lt_mul_of_pos_right hη' hd0]
    exact_mod_cast h
  let K := ((d:ℝ)+1)^2 * (2*(d:ℝ))^d * (d:ℝ)^d
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => (Real.log (n:ℝ)) ^ (ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ht.eventually (eventually_ge_atTop 1)).and (ht'.eventually (eventually_ge_atTop K)))
  refine ⟨d, N, hbd, ?_⟩
  intro n hn
  let L := Real.log (n:ℝ)
  have hL : 1 ≤ L := (hN n hn).1
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hK : K ≤ L^(ε/2) := (hN n hn).2
  refine ⟨hL, ?_⟩
  intro m k c h hm hmk he
  obtain ⟨e, he₁, he₂⟩ := scale_factor (ε := ε) hL hd1 hs hm hmk he
  have hpow : (2*(d:ℝ))^(m+k) ≤ (2*(d:ℝ))^d :=
    pow_le_pow_right₀ (by linarith) hmk
  push_cast
  calc
    _ = (((d:ℝ)+1)^2 * (2*(d:ℝ))^(m+k)) * ((c:ℝ)^(m-1) * (h:ℝ)^k) * L^(target b ε) := by
      dsimp [L]
      ring
    _ ≤ (((d:ℝ)+1)^2 * (2*(d:ℝ))^d) * ((d:ℝ)^d * L^e) * L^(target b ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
        he₁ (by positivity) (by positivity)) (by positivity)
    _ = K * L^e * L^(target b ε) := by unfold K; ring
    _ ≤ L^(ε/2) * L^e * L^(target b ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)
    _ = L^(ε/2 + e + target b ε) := by rw [Real.rpow_add hpos, Real.rpow_add hpos]
    _ ≤ L^(weight m k (ε/2)) := Real.rpow_le_rpow_of_exponent_le hL he₂

end GR02

namespace GR02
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

theorem anchor {P E X Z : Finset ℤ} {w v : ℤ → ℝ} {p : ℤ} {b : ℕ}
    (hx : 0 ∈ X) (hxp : ∀ j ∈ X, p+j ∈ P) (hzp : ∀ j ∈ Z, p+j ∈ E)
    (hb : 6*X.card + Z.card ≤ b) (hv : ∀ j ∈ Z, 0 < v j)
    (he : ∀ z, cv Z v (ind P) z = cv X (ind X) w z) :
    ∃ A B : Finset ℤ, A ⊆ P ∧ p ∈ A ∧ B ⊆ E ∧ 6*A.card + B.card ≤ b ∧
      ∃ u : ℤ → ℝ, (∀ j ∈ B, 0 < u j) ∧
        ∀ z, cv B u (ind P) z = cv A (ind A) w z := by
  let t := fun j : ℤ => p+j
  have hi : Function.Injective t := fun _ _ h => add_left_cancel h
  refine ⟨X.image t,Z.image t,image_subset_iff.mpr hxp,mem_image.mpr ⟨0,hx,add_zero p⟩,
    image_subset_iff.mpr hzp,?_,fun z => v (z-p),?_,?_⟩
  · rwa [card_image_of_injective _ hi,card_image_of_injective _ hi]
  · intro i hj
    obtain ⟨j,hjz,rfl⟩ := mem_image.mp hj
    simpa only [t, add_sub_cancel_left] using hv j hjz
  · intro z
    unfold cv
    rw [sum_image hi.injOn,sum_image hi.injOn]
    refine Eq.trans ?_ ((he (z-p)).trans ?_)
    · refine sum_congr rfl fun j _ => ?_
      dsimp only
      rw [show t j - p = j by dsimp [t]; omega,
        show z - t j = z - p - j by dsimp [t]; omega]
    · refine sum_congr rfl fun j hj => ?_
      rw [show z - t j = z - p - j by dsimp [t]; omega]
      simp [ind, hj, mem_image_of_mem t hj]

end
end GR02

namespace GR02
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
end GR02

namespace GR02
open Finset
noncomputable section

private theorem union_cost {α : Type} (D : Finset α) (f : α → Finset ℕ)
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

def affordable (η L : ℝ) (b d c h m k : ℕ) : Prop :=
  (m+k=d ∧ (c:ℝ) ≤ L^((3:ℝ)-η) ∧ (h:ℝ) ≤ L^((1:ℝ)/2-η)) ∨
  (b < 6*m+k ∧ c ≤ d ∧ h ≤ d)

def savings (η ε L : ℝ) (b d : ℕ) : Prop :=
  ∀ m k c h : ℕ, 0 < m → m+k ≤ d → affordable η L b d c h m k →
    (((d+1)^2 * ((2*d)^(m+k) * c^(m-1) * h^k) : ℕ):ℝ) * L^(target b ε)
      ≤ L^(weight m k (ε/2))

def sieveAt (P E : Finset ℤ) (n d : ℕ) (L ε : ℝ) : Prop :=
  ∀ a : Node, 0 < a.1.card → a.1.card + a.2.card ≤ d →
    ((subsetHits n P E a).card : ℝ) * L^(weight a.1.card a.2.card (ε/2)) ≤ n

def counted (S : Finset Node) (d c h : ℕ) : Prop :=
  ∀ m k : ℕ, (S.filter fun a => a.1.card = m ∧ a.2.card = k).card ≤
    (2*d)^(m+k) * c^(m-1) * h^k

theorem count_cover {η ε L : ℝ} {n b d c h : ℕ} {P E : Finset ℤ} {U : Finset ℕ}
    (hL : 1 ≤ L) (hac : savings η ε L b d) (hsv : sieveAt P E n d L ε)
    (hu : ∀ x ∈ U, x ≤ n)
    (S : Finset Node) (hs : counted S d c h)
    (hcov : ∀ x ∈ U, ∃ a ∈ S, fits P E (x:ℤ) a ∧ 0 < a.1.card ∧ a.1.card+a.2.card ≤ d ∧
       affordable η L b d c h a.1.card a.2.card) :
    (U.card:ℝ) * L^(target b ε) ≤ n := by
  classical
  let D := range (d+1) ×ˢ range (d+1)
  let bucket := fun mk : ℕ × ℕ => S.filter fun a =>
    (a.1.card = mk.1 ∧ a.2.card = mk.2) ∧
      0 < a.1.card ∧ a.1.card+a.2.card ≤ d ∧ affordable η L b d c h a.1.card a.2.card
  let F := fun mk => (bucket mk).biUnion (subsetHits n P E)
  have hsub : U ⊆ D.biUnion F := by
    intro x hx
    obtain ⟨a, ha, hfit, hm, hk, haff⟩ := hcov x hx
    refine mem_biUnion.mpr ⟨(a.1.card, a.2.card), mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    apply mem_biUnion.mpr
    refine ⟨a, mem_filter.mpr ⟨ha, ⟨rfl,rfl⟩, hm, hk, haff⟩, ?_⟩
    simp only [subsetHits, mem_filter, mem_Icc]
    exact ⟨⟨Nat.zero_le x, hu x hx⟩,hfit⟩
  have hL' : 0 < L := lt_of_lt_of_le one_pos hL
  have hW := (Real.rpow_pos_of_pos hL' (target b ε)).le
  have hD : D.card = (d+1)^2 := by simp [D, sq]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hW).trans
  apply union_cost D F (by positivity) hW
  intro mk _
  apply union_cost (bucket mk) (subsetHits n P E) (by positivity) (mul_nonneg (by positivity) hW)
  intro a ha
  obtain ⟨_, ⟨e₁,e₂⟩, hpos, hle, haf⟩ := mem_filter.mp ha
  have hcard : (bucket mk).card ≤ (2*d)^(a.1.card+a.2.card)*c^(a.1.card-1)*h^a.2.card := by
    rw [e₁,e₂]
    refine le_trans (card_le_card ?_) (hs mk.1 mk.2)
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
  apply le_trans _ (hsv a hpos hle)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hD, mul_left_comm, ← mul_assoc, ← Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hcard)) hW).trans (hac _ _ _ _ hpos hle haf)

end
end GR02

namespace GR02
open Finset
noncomputable section

def localized (P E : Finset ℤ) (w : ℤ → ℝ) (b : ℕ) (p : ℤ) : Prop :=
  ∃ X Y : Finset ℤ, X ⊆ P ∧ p ∈ X ∧ Y ⊆ E ∧
    6*X.card + Y.card ≤ b ∧ ∃ v : ℤ → ℝ, (∀ j ∈ Y, 0 < v j) ∧
    ∀ z : ℤ, cv Y v (ind P) z = cv X (ind X) w z

theorem cover_twice {η ε L : ℝ} {n b d : ℕ} {P E C H : Finset ℤ} {U : Finset ℕ}
    {f g w : ℤ → ℝ} (hL : 1 ≤ L) (hbd : b < d)
    (hac : savings η ε L b d) (hsv : sieveAt P E n d L ε)
    (hu : ∀ x ∈ U, x ≤ n) (hp : ∀ x ∈ U, (x:ℤ) ∈ P)
    (hbad : ∀ x ∈ U, ¬ localized P E w b x)
    (hP : P.Nonempty) (hdis : Disjoint P E)
    (hC : C.Nonempty) (hH : H.Nonempty)
    (hcardC : (C.card:ℝ) ≤ L^((3:ℝ)-η)) (hcardH : (H.card:ℝ) ≤ L^((1:ℝ)/2-η))
    (hf : ∀ j ∈ C, f j ≠ 0) (hg : ∀ j ∈ H, g j ≠ 0)
    (hw : ∀ z ∈ E, 0 ≤ w z) (hw0 : ∀ j ∉ E, w j = 0)
    (he : ∀ z, cv C f (ind P) z = cv H g w z) :
    (U.card:ℝ) * L^(target b ε) ≤ n := by
  classical
  have hd : 0 < d := by omega
  obtain ⟨S,hs,hcov,hcount⟩ := Conjectures.TriangleLogSaving.Gr01 P E C H
    hP hdis hC hH f g w hf hg hw hw0 he d hd
  by_cases hall : ∀ a ∈ S, a.1.card + a.2.card = d
  · refine count_cover (c := C.card) (h := H.card) hL hac hsv hu S hcount ?_
    intro x hx
    obtain ⟨a,ha,haP,haE⟩ := hcov x (hp x hx)
    exact ⟨a, ha, ⟨haP,haE⟩, card_pos.mpr ⟨0,(hs a ha).1⟩, (hall a ha).le,
      Or.inl ⟨hall a ha,hcardC,hcardH⟩⟩
  · push Not at hall
    obtain ⟨a,ha,ha'⟩ := hall
    obtain ⟨ha0,_,hale,hacl⟩ := hs a ha
    obtain ⟨Z,hZ,hZn,v,hv,hve⟩ :=
      switchCert hC hH hf hg hw0 he ha0 (hacl (lt_of_le_of_ne hale ha'))
    have hfn : ∀ j ∈ Z, v j ≠ 0 := fun j hj => (hv j hj).ne'
    have hgn : ∀ j ∈ a.1, ind a.1 j ≠ 0 := by
      intro j hj
      simp [ind, hj]
    have hx : a.1.Nonempty := ⟨0,ha0⟩
    obtain ⟨T,ht,htcov,htcount⟩ :=
      Conjectures.TriangleLogSaving.Gr01 P E Z a.1 hP hdis hZn hx v (ind a.1) w
        hfn hgn hw hw0 hve d hd
    refine count_cover (c := Z.card) (h := a.1.card) hL hac hsv hu T htcount ?_
    intro x hxU
    obtain ⟨t,hT,htP,htE⟩ := htcov x (hp x hxU)
    obtain ⟨ht0,_,htle,htcl⟩ := ht t hT
    have hzle := card_le_card hZ
    refine ⟨t,hT,⟨htP,htE⟩,card_pos.mpr ⟨0,ht0⟩,htle,Or.inr ⟨?_,by omega,by omega⟩⟩
    by_contra! h
    obtain ⟨R,hR,_,u,hu',hue⟩ :=
      switchCert hZn hx hfn hgn hw0 hve ht0 (htcl (by omega))
    have hrle := card_le_card hR
    exact hbad x hxU (anchor ht0 htP (fun j hj => htE j (hR hj)) (by omega) hu' hue)

end
end GR02

open scoped Classical in
theorem GR02.nat_image (P : Finset ℕ) :
    P.image (fun x => (x:ℤ)) = P.image (fun x : ℕ => (x:ℤ)) := by
  ext z
  simp [Finset.pure_def, eq_comm]

theorem Conjectures.TriangleLogSaving.Gr02 : (open scoped Classical in
∀ η : ℝ, 0 < η → 2*η < 1 → ∀ b : ℕ, 7 ≤ b → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, P.Nonempty → P ⊆ A → P ∪ Q ⊆ B → Disjoint Q A →
∀ s : ℤ, s ≠ 0 → (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
let E := U \ (A ∪ P ∪ Q)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let cert := fun (w : ℕ → ℝ) (a b : ℝ) =>
 ∃ C H : Finset ℤ, C.Nonempty ∧ H.Nonempty ∧ (C.card:ℝ) ≤ a ∧ (H.card:ℝ) ≤ b ∧
 ∃ f g : ℤ → ℝ, (∀ j ∈ C, f j ≠ 0) ∧ (∀ j ∈ H, g j ≠ 0) ∧
 ∀ z : ℤ, cv C f (ind Pz) z = cv H g (ext w) z
let small := fun w => cert w (L^((3:ℝ)-η)) (L^((1:ℝ)/2-η))
∀ w : ℕ → ℝ, (∀ x ∈ E, 0 ≤ w x) → (∃ x ∈ E, 0 < w x) → small w →
let localEq := fun (p : ℕ) => ∃ X Y : Finset ℤ, X ⊆ Pz ∧ (p:ℤ) ∈ X ∧ Y ⊆ Ez ∧
 6*X.card + Y.card ≤ b ∧ ∃ v : ℤ → ℝ, (∀ j ∈ Y, 0 < v j) ∧
 ∀ z : ℤ, cv Y v (ind Pz) z = cv X (ind X) (ext w) z
((@Finset.filter ℕ (fun p => ¬ localEq p) (fun _ => Classical.propDecidable _) P).card:ℝ) *
 L^(((b:ℝ)+1)/2-ε) ≤ n) := by
  classical
  intro η hη hη' b _ ε hε
  obtain ⟨d,N,hd,hN⟩ := GR02.scales hη hη' hε b
  obtain ⟨M,hM⟩ := GR02.uniform Conjectures.TriangleLogSaving.Gc07 d (half_pos hε)
  refine ⟨max N M, ?_⟩
  intro n hn h0 hn' L I A B U P Q hP hA hB hQ s hs ht E cv ind
  simp (config := { zeta := false }) only [GR02.nat_image]
  intro Pz Ez ext cert small w
    hw _ hsmall localEq
  obtain ⟨C,H,hC,hH,hc,hh,f,g,hf,hg,he⟩ := hsmall
  obtain ⟨hL,hcost⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hsi : GR02.sieveAt Pz Ez n d L ε :=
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
  have hw' : ∀ z ∈ Ez, 0 ≤ ext w z := by
    intro z hz
    rw [show ext w z = w z.toNat by simp only [ext, ite_eq_left hz]]
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    simpa using hw p hp
  have hw0 : ∀ z ∉ Ez, ext w z = 0 := fun z hz => ite_eq_right hz
  refine GR02.cover_twice (η := η) (ε := ε) (L := L) (w := ext w) (f := f) (g := g)
    hL hd hcost hsi ?_ ?_ ?_ (hP.image (fun x : ℕ => (x:ℤ))) hdis hC hH hc hh hf hg hw' hw0 he
  · intro x hx
    simp only [Finset.mem_filter] at hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hA hx.1)).1).1).2
  · intro x hx
    simp only [Finset.mem_filter] at hx
    exact Finset.mem_image_of_mem _ hx.1
  · intro x hx
    simp only [Finset.mem_filter] at hx
    exact hx.2
