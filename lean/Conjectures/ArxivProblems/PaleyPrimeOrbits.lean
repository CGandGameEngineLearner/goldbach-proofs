import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueOrbits

/-
Effective prime case of Problem 4, Goryainov, Masley and Shalaginov,
arXiv:2102.03822v3. The two models and their correspondence are prior work.
See also Chen, Goryainov and Hu, arXiv:2410.04024v1.

The transfer, binomial minors and marked charts here adapt the arguments
in PaleyCliqueGap and PaleyCliqueOrbits. We use their uniform reductions
at exponent one. New ingredients include the rectangular signed bounds,
residue compression, and simultaneous use of the six degree rectangles.
-/

/-! Signed rectangular variant of the Hermite transfer from PaleyCliqueGap.Rows.
    In this file the two widths are A+1 and B+1. -/
noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove
variable {K : Type*} [Field K] {R : Type*} {p n d A B : ℕ} {S : Finset K}

/-- Axis multipliers at all indices and the remaining multipliers at 0 and p. -/
abbrev TileIndex (A B d : ℕ) :=
  Fin 3 × ((Fin (2*d+1) × (Fin (A+1) ⊕ Fin B)) ⊕ (Bool × Fin A × Fin B))

def listed (A B : ℕ) (Y Z : R → K) (L : Fin 3 → R → K) (p d : ℕ) : TileIndex A B d → (R → K)
  | (j, .inl (r, .inl a)) => tile Y Z L d j r a 0
  | (j, .inl (r, .inr b)) => tile Y Z L d j r 0 (b.val+1)
  | (j, .inr (e, a, b)) => tile Y Z L d j (if e then p else 0) (a.val+1) (b.val+1)

def tiles (A B : ℕ) (Y Z : R → K) (L : Fin 3 → R → K) (p d : ℕ) : Submodule K (R → K) :=
  Submodule.span K (Set.range (listed A B Y Z L p d))

lemma tiles_bound (Y Z : R → K) (L : Fin 3 → R → K) (p d : ℕ) :
    Module.finrank K (tiles A B Y Z L p d) ≤ 3*((2*d+1)*(A+B+1)+2*A*B) := by
  apply (finrank_range_le_card (R := K) (listed A B Y Z L p d)).trans
  simp only [TileIndex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  exact le_of_eq (by ring)

lemma tile_mem (Y Z : R → K) (L : Fin 3 → R → K) {p d : ℕ} [CharP K p]
    (hp : 2 ≤ p) (hd : 2*d = p+1) (j : Fin 3) (r a b : ℕ)
    (hr : r ≤ 2*d) (ha : a < A+1) (hb : b < B+1) :
    tile Y Z L d j r a b ∈ tiles A B Y Z L p d := by
  let W := tiles A B Y Z L p d
  have base : ∀ i, listed A B Y Z L p d i ∈ W :=
    fun i ↦ Submodule.subset_span (Set.mem_range_self i)
  induction r using Nat.strong_induction_on generalizing a b with
  | ind r ih =>
    cases b with
    | zero => exact base (j, .inl (⟨r, by omega⟩, .inl ⟨a, ha⟩))
    | succ b =>
      cases a with
      | zero => exact base (j, .inl (⟨r, by omega⟩, .inr ⟨b, by omega⟩))
      | succ a =>
        cases r with
        | zero => exact base (j, .inr (false, ⟨a, by omega⟩, ⟨b, by omega⟩))
        | succ r =>
          cases r with
          | zero =>
            rw [tile_one]
            exact W.smul_mem _ (W.add_mem (ih 0 (by omega) _ _ (by omega) ha (by omega))
              (ih 0 (by omega) _ _ (by omega) (by omega) hb))
          | succ r =>
            by_cases he : r+2 = p
            · rw [show r+1+1 = p from he]
              exact base (j, .inr (true, ⟨a, by omega⟩, ⟨b, by omega⟩))
            have hne : ((r+2 : ℕ) : K) ≠ 0 := by
              rw [Ne, CharP.cast_eq_zero_iff K p]
              rintro ⟨k, hk⟩
              have hk2 : 2 ≤ k := by
                by_contra! h
                interval_cases k <;> simp at hk
                omega
              have hl : p*2 ≤ p*k := Nat.mul_le_mul_left p hk2
              omega
            apply (W.smul_mem_iff hne).mp
            rw [tile_step]
            exact W.add_mem (W.smul_mem _
              (W.add_mem (ih (r+1) (by omega) _ _ (by omega) ha (by omega))
                (ih (r+1) (by omega) _ _ (by omega) (by omega) hb)))
              (W.smul_mem _ (ih r (by omega) _ _ (by omega) (by omega) (by omega)))

lemma tile_eval_mem (Y Z : R → K) (L : Fin 3 → R → K) {p d : ℕ} [CharP K p]
    (hp : 2 ≤ p) (hd : 2*d = p+1) (j : Fin 3) (a : Fin (A+1)) (b : Fin (B+1)) (t : K) :
    (fun i ↦ L j i * (Y i ^ a.val * Z i ^ b.val) * ((t-Y i)^d * (t-Z i)^d)) ∈
      tiles A B Y Z L p d := by
  have he : (fun i ↦ L j i * (Y i ^ a.val * Z i ^ b.val) * ((t-Y i)^d * (t-Z i)^d)) =
      ∑ r ∈ range (2*d+1), t^r • tile Y Z L d j r a b := by
    funext i
    rw [← pair_eval, eval_eq_sum_range, pair_natDegree, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [tile, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _
    (tile_mem Y Z L hp hd j r a b (by simpa using hr) a.isLt b.isLt)

def signedFactors (ε : K → K) (x z : R → K) (j : Fin 3) (i : R) : K :=
  ε (x i) * ε (z i) * factors x z j i

def headWeight (A B : ℕ) (Y Z : R → K) (a : Fin (A+1) × Fin (B+1)) (i : R) : K :=
  Y i ^ a.1.val * Z i ^ a.2.val

/-- The leading coefficient need not carry the endpoint signs. -/
def signedTiles (A B : ℕ) (ε : K → K) (x z Y Z : R → K) (p d : ℕ) : Submodule K (R → K) :=
  tiles A B Y Z (signedFactors ε x z) p d ⊔ Submodule.span K (Set.range (headWeight A B Y Z))

lemma signedTiles_bound [Fintype R] (hd : 2*d=p+1) (ε : K → K) (x z Y Z : R → K) :
    Module.finrank K (signedTiles A B ε x z Y Z p d) ≤ 3*p*(A+B+1)+7*(A+1)*(B+1) := by
  have h₁ := tiles_bound (A:=A) (B:=B) Y Z (signedFactors ε x z) p d
  have h₂ := finrank_range_le_card (R := K) (headWeight A B Y Z)
  simp only [Fintype.card_prod, Fintype.card_fin] at h₂
  change Module.finrank K (Submodule.span K (Set.range (headWeight A B Y Z))) ≤ (A+1)*(B+1) at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (tiles A B Y Z (signedFactors ε x z) p d)
    (Submodule.span K (Set.range (headWeight A B Y Z)))
  unfold signedTiles
  rw [hd] at h₁
  linarith [Nat.zero_le (Module.finrank K ↥(tiles A B Y Z (signedFactors ε x z) p d ⊓ Submodule.span K (Set.range (headWeight A B Y Z))))]

lemma transfer_signed [Fintype R] [CharP K p] (hp : 2 ≤ p) (hd : 2*d = p+1)
    (hn : n=d+1) (hc : S.card=n)
    (x z Y Z : R → K) {ε : K → K} (hs : ∀ t ∈ S, ε t * ε t = 1)
    (hx : ∀ i, ∀ t ∈ S, (t - x i)^d = ε t * ε (x i) * (t^p - Y i)^d)
    (hz : ∀ i, ∀ t ∈ S, (t - z i)^d = ε t * ε (z i) * (t^p - Z i)^d)
    (a : Fin (A+1)) (b : Fin (B+1)) (k : ℕ) :
    (fun i ↦ (C (Y i ^ a.val * Z i ^ b.val) * pair n (x i) (z i)).coeff k) ∈
      signedTiles A B ε x z Y Z p d := by
  let W := signedTiles A B ε x z Y Z p d
  let F := fun i ↦ C (Y i ^ a.val * Z i ^ b.val) * pair n (x i) (z i)
  let V := fun (t : K) (j : Fin 3) (i : R) ↦
    factors x z j i * (Y i ^ a.val * Z i ^ b.val) * ((t-x i)^d * (t-z i)^d)
  have hB : ∀ t ∈ S, ∀ j, V t j ∈ W := by
    intro t ht j
    have he : V t j = (fun i ↦ signedFactors ε x z j i * (Y i ^ a.val * Z i ^ b.val) *
        ((t^p-Y i)^d * (t^p-Z i)^d)) := by
      funext i
      simp only [V, hx i t ht, hz i t ht, signedFactors]
      linear_combination (ε (x i) * ε (z i) * factors x z j i * (Y i ^ a.val * Z i ^ b.val) *
        ((t^p-Y i)^d * (t^p-Z i)^d)) * hs t ht
    rw [he]
    exact Submodule.mem_sup_left (tile_eval_mem Y Z (signedFactors ε x z) hp hd j a b _)
  apply hermite_mem hc F W
  · intro i
    exact (natDegree_C_mul_le _ _).trans (pair_natDegree _ _ _).le
  · apply Submodule.mem_sup_right
    simp only [F, coeff_C_mul, pair_top, mul_one]
    exact Submodule.subset_span ⟨(a,b), rfl⟩
  · intro t ht
    have hv : (fun i ↦ (F i).eval t) = t^2 • V t 0 - t • V t 1 + V t 2 := by
      funext i
      simp only [F, V, eval_mul, eval_C, pair_eval, hn, pow_succ,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, factors]
      norm_num
      ring
    rw [hv]
    exact W.add_mem (W.sub_mem (W.smul_mem _ (hB t ht 0))
      (W.smul_mem _ (hB t ht 1))) (hB t ht 2)
  · intro t ht
    have hv : (fun i ↦ (derivative (F i)).eval t) =
        (n : K) • ((2*t) • V t 0 - V t 1) := by
      funext i
      simp only [F, V, derivative_mul, derivative_C, zero_mul, zero_add, hn, pair_derivative,
        eval_mul, eval_C, eval_X, eval_sub, pair_eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        factors]
      norm_num
      ring
    rw [hv]
    exact W.smul_mem _ (W.sub_mem (W.smul_mem _ (hB t ht 0)) (hB t ht 1))

end PrimeTail
end

/-! The displacement X ↦ X^p turns the rows into a single family of
residue equations. Each residue is charged for its full coefficient span. -/
noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove

variable {K : Type*} [Field K] {p A B n d : ℕ}

lemma blocks {T : Type*} [AddCommMonoid T] (f : ℕ → T) (a l : ℕ) :
    ∑ i ∈ range (a*l), f i = ∑ k ∈ range l, ∑ r ∈ range a, f (r*l+k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]

lemma fold_dvd [CharP K p] [Fact p.Prime] (P : K[X]) (z : K)
    (hdeg : P.natDegree < (A+1)*p)
    (hz : ∀ k : Fin p, ∑ a : Fin (A+1), (z^p)^a.val * P.coeff (a.val*p+k.val) = 0) :
    (X-C z)^p ∣ P := by
  have et : (X-C z)^p = (X:K[X])^p-C (z^p) := by rw [sub_pow_char, map_pow]
  rw [et, P.as_sum_range_C_mul_X_pow' hdeg, blocks]
  apply dvd_sum
  intro k hk
  have ee := hz ⟨k,mem_range.mp hk⟩
  rw [Fin.sum_univ_eq_sum_range (fun a => (z^p)^a * P.coeff (a*p+k))] at ee
  have hzero : ∑ a ∈ range (A+1),
      C (P.coeff (a*p+k)) * C (z^p)^a * (X:K[X])^k = 0 := by
    have hh := congrArg (fun y : K => C y * X^k) ee
    simpa only [map_sum,map_mul,map_pow,map_zero,sum_mul,mul_sum,zero_mul,mul_comm] using hh
  rw [← sub_zero (∑ a ∈ range (A+1), C (P.coeff (a*p+k)) * X^(a*p+k)), ← hzero,
    ← sum_sub_distrib]
  apply dvd_sum
  intro a _
  rw [pow_add, mul_comm a p, pow_mul]
  convert dvd_mul_of_dvd_right
    (sub_dvd_pow_sub_pow ((X:K[X])^p) (C (z^p)) a)
    (C (P.coeff (p*a+k))*X^k) using 1
  ring

section
variable {J R : Type*} [Fintype J] {M : J → ℕ}
    (F : J → R → K[X]) (z : R → K) (V : Submodule K (R → K))

def combo (c : ∀ j, degreeLT K (M j)) (i : R) :=
  ∑ j, (c j).val * F j i

def packed (A p : ℕ) (c : ∀ j, degreeLT K (M j)) (k : Fin p) (i : R) :=
  ∑ a : Fin (A+1), (z i ^ p)^a.val * (combo F c i).coeff (a.val*p + k.val)

variable (hm : ∀ j k (a : Fin (A+1)), (fun i ↦ (z i ^ p)^a.val * (F j i).coeff k) ∈ V)

include hm in
lemma packed_mem (c : ∀ j, degreeLT K (M j)) (k : Fin p) :
    packed F z A p c k ∈ V := by
  have e : packed F z A p c k =
      ∑ a : Fin (A+1), ∑ j, ∑ ab ∈ antidiagonal (a.val*p + k.val),
        (c j).val.coeff ab.1 • (fun i ↦ (z i^p)^a.val * (F j i).coeff ab.2) := by
    funext i
    simp only [packed,combo,finsetSum_coeff,coeff_mul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul, mul_sum, mul_left_comm]
  rw [e]
  exact V.sum_mem fun a _ ↦ V.sum_mem fun j _ ↦ V.sum_mem fun ab _ ↦
    V.smul_mem _ (hm j ab.2 a)

def residueMap (M : J → ℕ) (hm : ∀ j k (a : Fin (A+1)),
    (fun i ↦ (z i ^ p)^a.val * (F j i).coeff k) ∈ V) :
    (∀ j, degreeLT K (M j)) →ₗ[K] (Fin p → V) where
  toFun c k := ⟨_, packed_mem F z V hm c k⟩
  map_add' c e := by
    funext k
    apply Subtype.ext
    funext i
    change packed F z A p (c+e) k i = packed F z A p c k i + packed F z A p e k i
    simp only [packed,combo,Pi.add_apply,Submodule.coe_add,add_mul,sum_add_distrib,coeff_add,mul_add]
  map_smul' a c := by
    funext k
    apply Subtype.ext
    funext i
    change packed F z A p (a • c) k i = a • packed F z A p c k i
    simp only [packed,combo,Pi.smul_apply,Submodule.coe_smul_of_tower,
      smul_mul_assoc, ← Finset.smul_sum]
    rw [smul_eq_mul, Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [← C_mul', coeff_C_mul, mul_left_comm]

include hm in
theorem residue_kernel [Fintype R] [CharP K p] [Fact p.Prime]
    (hpos : ∀ j, 0 < M j)
    (hd : ∀ j i, M j + (F j i).natDegree ≤ (A+1)*p)
    (hc : p * Module.finrank K V < ∑ j, M j) :
    ∃ c : J → K[X], c ≠ 0 ∧ (∀ j, (c j).natDegree < M j) ∧
      ∀ i, (X-C (z i))^p ∣ ∑ j, c j * F j i := by
  let : ∀ j, Module.Finite K (degreeLT K (M j)) :=
    fun j => Module.Finite.equiv (degreeLTEquiv K (M j)).symm
  have hdim (j : J) : Module.finrank K (degreeLT K (M j)) = M j := by
    rw [(degreeLTEquiv K (M j)).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hlt : Module.finrank K (Fin p → V) < Module.finrank K (∀ j, degreeLT K (M j)) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simpa only [hdim, sum_const, nsmul_eq_mul, card_univ,Fintype.card_fin,Nat.cast_id] using hc
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := residueMap F z V M hm) hlt
  obtain ⟨c,h0,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨fun j ↦ (c j).val, ?_, fun j ↦ poly_short (hpos j) _, ?_⟩
  · exact fun he => hne (funext fun j ↦ Subtype.ext (congrFun he j))
  intro i
  change (X-C (z i))^p ∣ combo F c i
  apply fold_dvd (A:=A)
  · have hp : 0 < p := (Fact.out : p.Prime).pos
    refine lt_of_le_of_lt (b := (A+1)*p-1) ?_ (Nat.sub_lt (by positivity) (by decide))
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact natDegree_mul_le.trans (by
      have := poly_short (hpos j) (c j)
      have := hd j i
      omega)
  intro k
  rw [LinearMap.mem_ker] at h0
  exact congrFun (congrArg Subtype.val (congrFun h0 k)) i
end
end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


def room (D N r : ℕ) := (N-(r-D))*(D-2)-4

def margin (p D A B : ℕ) : Prop :=
  2*p*(3*p*(A+B+1)+7*(A+1)*(B+1)) + 8*(D+2*A)*(B+1) <
    ((2*D+2*A+1)*(2*A))*(D-2)*(B+1)

lemma count_room (hD : 7 ≤ D) (hN : 0 < N) :
    2 * (∑ r : Fin (D+N), room D N r.val) + 8*(D+N) =
      ((2*D+N+1)*N)*(D-2) := by
  rw [Fin.sum_univ_eq_sum_range (room D N)]
  have hh : ∑ r ∈ range (D+N), (room D N r+4) =
      (∑ r ∈ range (D+N), (N-(r-D))) * (D-2) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro r hr
    have hx : 0 < N-(r-D) := by
      have := mem_range.mp hr
      omega
    exact Nat.sub_add_cancel (by have := Nat.mul_le_mul_right (D-2) (show 1 ≤ N-(r-D) from hx); omega : 4 ≤ (N-(r-D))*(D-2))
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hh
  have he : 2 * (∑ r ∈ range (D+N), (N-(r-D))) = (2*D+N+1)*N := by
    rw [sum_range_add]
    have ea : (∑ r ∈ range D, (N-(r-D))) = D*N := by
      rw [← smul_eq_mul, ← card_range D, ← sum_const, card_range]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      omega
    rw [ea]
    have eb : (∑ r ∈ range N, (N-(D+r-D))) + ∑ r ∈ range N, r = N*N := by
      rw [← sum_add_distrib]
      trans ∑ _ ∈ range N, N
      · apply sum_congr rfl
        intro r hr
        have := mem_range.mp hr
        omega
      simp
    have ec : (∑ r ∈ range N, r)*2+N=N*N := by
      clear hh eb ea hN
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ]; nlinarith
    nlinarith
  rw [← he]
  nlinarith

lemma relation [CharP K p] [Fact p.Prime] (hp : 1301 ≤ p)
    (hd : 2*d = p+1) (hn : D=d+1) (hc : D ≤ S.card)
    {ε : K → K} (hs : ∀ t ∈ S, ε t * ε t = 1)
    (he : ∀ t ∈ S, ∀ z ∈ S, (t-z)^d = ε t * ε z * (t^p-z^p)^d)
    (hmarg : margin p D A B) (ha : 0 < A) :
    ∃ c : Fin (D+2*A) → Fin (B+1) → K[X], c ≠ 0 ∧
      (∀ r b, (c r b).natDegree < room D (2*A) r.val) ∧
      ∀ z ∈ S, ∀ w ∈ S, (X-C z)^p ∣
        ∑ r, ∑ b, c r b * C ((w^p)^b.val) * hasseDeriv r.val (pair D z w) := by
  classical
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hc
  let x : S × S → K := fun i ↦ i.1.val
  let z : S × S → K := fun i ↦ i.2.val
  let Y : S × S → K := fun i ↦ (x i)^p
  let Z : S × S → K := fun i ↦ (z i)^p
  let W := signedTiles A B ε x z Y Z p d
  let F : Fin (D+2*A) × Fin (B+1) → S × S → K[X] :=
    fun j i ↦ C (Z i ^ j.2.val) * hasseDeriv j.1.val (pair D (x i) (z i))
  let M : Fin (D+2*A) × Fin (B+1) → ℕ := fun j => room D (2*A) j.1.val
  have hm : ∀ j k (a : Fin (A+1)), (fun i ↦ (x i ^ p)^a.val * (F j i).coeff k) ∈ W := by
    intro j k a
    have h := transfer_signed (by omega : 2 ≤ p) hd hn ht x z Y Z (ε:=ε)
      (fun t ht' => hs t (hT ht'))
      (fun i t ht' ↦ he t (hT ht') i.1.val i.1.property)
      (fun i t ht' ↦ he t (hT ht') i.2.val i.2.property) a j.2 (k+j.1.val)
    convert W.smul_mem (↑((k+j.1.val).choose j.1.val) : K) h using 1
    funext i
    simp only [F,Y,coeff_C_mul,hasseDeriv_coeff,Pi.smul_apply,smul_eq_mul]
    ring
  have hpos : ∀ j, 0 < M j := by
    intro j
    have ht' : 1 ≤ 2*A-(j.1.val-D) := by omega
    unfold M room
    have := Nat.mul_le_mul_right (D-2) ht'
    omega
  have hb : ∀ j i, M j + (F j i).natDegree ≤ (A+1)*p := by
    intro j i
    have hu := (natDegree_C_mul_le (Z i ^ j.2.val)
       (hasseDeriv j.1.val (pair D (x i) (z i)))).trans (natDegree_hasseDeriv_le _ _)
    rw [pair_natDegree] at hu
    have hv := Nat.mul_le_mul_right (D-2) (Nat.sub_le (2*A) (j.1.val-D))
    have hM := hpos j
    unfold M room at hM ⊢
    unfold F
    have hd' : p = 2*(D-2)+1 := by omega
    have hw : (A+1)*p = 2*A*(D-2)+2*D+A-3 := by
      apply (Nat.eq_sub_of_add_eq (by rw [hd']; ring_nf; omega))
    omega
  have hdim : p*Module.finrank K W < ∑ j, M j := by
    have h := signedTiles_bound (A:=A) (B:=B) hd ε x z Y Z
    refine lt_of_le_of_lt (Nat.mul_le_mul_left p h) ?_
    simp only [M,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← mul_sum]
    have he' := congrArg (fun t => (B+1)*t) (count_room (D:=D) (N:=2*A) (by omega) (by omega))
    unfold margin at hmarg
    nlinarith only [hmarg, he']
  obtain ⟨c, hne, hdeg, hzero⟩ := residue_kernel F x W hm hpos hb hdim
  refine ⟨fun r b ↦ c (r,b), ?_, fun r b ↦ hdeg (r,b), ?_⟩
  · intro h
    exact hne (funext fun j => congrFun (congrFun h j.1) j.2)
  intro u hu v hv
  have h := hzero (⟨u,hu⟩, ⟨v,hv⟩)
  simpa only [F,x,z,Z,Fintype.sum_prod_type,mul_assoc] using h

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}

/-! Eliminate a consecutive block of binomial columns, allowing an
offset s for derivatives of order at least D. -/
lemma shift_top {p n : ℕ} [CharP K p] (hp : p.Prime) (m : Fin n)
    (D : K[X]) (k u s : ℕ) (A : Fin n → K[X]) (hku : k ≤ m.val) (hsm : s ≤ m.val) (hm : m.val ≤ u+s)
    (hu : u+k < p)
    (haway : ∀ r : Fin n, r.val+k < m.val ∨ m.val < r.val → D ∣ A r)
    (hrow : ∀ j ≤ k, D ∣ ∑ r : Fin n, C (band K u (s+j) r.val) * A r) :
    D ∣ A m := by
  induction k generalizing u A with
  | zero =>
    have h := hrow 0 le_rfl
    rw [← add_sum_erase _ _ (mem_univ m)] at h
    have hrest : D ∣ ∑ r ∈ univ.erase m, C (band K u (s+0) r.val) * A r := by
      apply dvd_sum
      intro r hr
      have hne : r.val ≠ m.val := fun e => (mem_erase.mp hr).1 (Fin.ext e)
      exact dvd_mul_of_dvd_right (haway r (by omega)) _
    have htop := dvd_sub h hrest
    rw [add_sub_cancel_right, band, Nat.add_zero, ite_eq_left hsm] at htop
    exact remove_scalar (cast_choose_ne_zero hp (by omega) (by omega)) htop
  | succ k ih =>
    let l := m.val-(k+1)
    let A' : Fin n → K[X] := fun r => C ((r.val:K)-l) * A r
    have haw : ∀ r : Fin n, r.val+k < m.val ∨ m.val < r.val → D ∣ A' r := by
      intro r hr
      by_cases he : r.val = l
      · simp [A', he]
      · exact dvd_mul_of_dvd_right (haway r (by dsimp [l] at he; omega)) _
    have hrow' : ∀ j ≤ k, D ∣ ∑ r : Fin n, C (band K (u+1) (s+j) r.val) * A' r := by
      intro j hj
      have h1 := hrow j (by omega)
      have h2 := hrow (j+1) (by omega)
      have h3 := dvd_add (dvd_mul_of_dvd_right h2 (C ((u:K)+1)))
        (dvd_mul_of_dvd_right (dvd_add h1 h2) (C (((s+j:ℕ):K)-l)))
      convert h3 using 1
      simp only [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro r _
      dsimp [A']
      rw [← mul_assoc, ← map_mul, ← band_step]
      simp only [map_add, map_mul, Nat.add_assoc]
      ring
    have htop := ih (u+1) A' (by omega) (by omega) (by omega) haw hrow'
    have hml : (m.val:K) - l ≠ 0 := by
      rw [← Nat.cast_sub (by dsimp [l]; omega), Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by dsimp [l]; omega) (by omega)
    exact remove_scalar hml htop


lemma shift_all [CharP K p] (hp : p.Prime) {n : ℕ} (m : Fin n)
    (P : K[X]) (k u s : ℕ) (A : Fin n → K[X]) (hsm : s+k ≤ m.val)
    (hm : m.val ≤ u+s) (hu : u+k < p)
    (haway : ∀ r : Fin n, r.val+k < m.val ∨ m.val < r.val → P ∣ A r)
    (hrow : ∀ j ≤ k, P ∣ ∑ r : Fin n, C (band K u (s+j) r.val) * A r) :
    ∀ r, P ∣ A r := by
  induction k generalizing m with
  | zero =>
    intro r
    by_cases h : r = m
    · subst r
      exact shift_top hp m P 0 u s A (by omega) (by omega) hm hu haway hrow
    exact haway r (by omega)
  | succ k ih =>
    have h := shift_top hp m P (k+1) u s A (by omega) (by omega) hm hu haway hrow
    let m' : Fin n := ⟨m.val-1,by omega⟩
    refine ih m' (by dsimp [m']; omega) (by dsimp [m']; omega) (by omega)
      ?_ (fun j hj => hrow j (by omega))
    intro r hr
    by_cases he : r=m
    · exact he.symm ▸ h
    exact haway r (by dsimp [m'] at hr; omega)

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


/-! Normalize a relation at a moving point. The power D is independent
of the number of Hasse derivatives. -/
lemma expand (z w : K) (r : ℕ) :
    hasseDeriv r (pair D z w) =
      ∑ j ∈ range (D+1), C (band K D j r) * C (D.choose j : K) *
        (X-C z)^(D-(r-j)) * (X-C w)^(D-j) := by
  unfold pair
  rw [mul_comm, hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => hasseDeriv i ((X-C w)^D) * hasseDeriv j ((X-C z)^D))]
  by_cases h : r ≤ D
  · rw [← sum_subset (range_mono (show r+1 ≤ D+1 by omega))
        (f := fun j => C (band K D j r) * C (D.choose j : K) *
          (X-C z)^(D-(r-j)) * (X-C w)^(D-j)) (by
          intro j _ hj
          have he : ¬ j ≤ r := by simpa using hj
          simp [band, he])]
    apply sum_congr rfl
    intro j hj
    have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [hasse_shift_power, hasse_shift_power, band, ite_eq_left hjr]
    ring
  · rw [← sum_subset (range_mono (show D+1 ≤ r+1 by omega))
        (f := fun j => hasseDeriv j ((X-C w)^D) * hasseDeriv (r-j) ((X-C z)^D)) (by
          intro j _ hj
          have he : D < j := by simpa using hj
          simp [hasse_shift_power,Nat.choose_eq_zero_of_lt he])]
    apply sum_congr rfl
    intro j hj
    have hjr : j ≤ r := by have := mem_range.mp hj; omega
    rw [hasse_shift_power, hasse_shift_power, band, ite_eq_left hjr]
    ring

variable {L : ℕ}
def entry (z : K) (c : Fin L → Fin B → K[X]) (m : Fin L) (r : Fin L) (b : Fin B) :=
  (X-C z)^(m.val-r.val) * c r b

def row (z : K) (D : ℕ) (c : Fin L → Fin B → K[X]) (m : Fin L) (j : ℕ) (b : Fin B) :=
  ∑ r : Fin L, C (band K D j r.val) * entry z c m r b

lemma normalize (z w : K) (c : Fin L → Fin B → K[X]) (m : Fin L)
    (htop : ∀ r : Fin L, m < r → ∀ b, c r b = 0)
    (hh : D+2*N ≤ p)
    (h : (X-C z)^p ∣ ∑ r, ∑ b, c r b * C ((w^p)^b.val) * hasseDeriv r.val (pair D z w)) :
    (X-C z)^(2*N) ∣ ∑ j ∈ range (D+1), ∑ b : Fin B,
       ((X-C z)^j * row z D c m j b) *
         ((X-C w)^(D-j) * C ((D.choose j : K) * (w^p)^b.val)) := by
  apply (mul_dvd_mul_iff_left (pow_ne_zero D (X_sub_C_ne_zero z))).mp
  rw [← pow_add]
  refine (pow_dvd_pow _ hh).trans ?_
  refine Dvd.dvd.trans (dvd_mul_of_dvd_right h ((X-C z)^m.val)) ?_
  apply dvd_of_eq
  simp only [expand, row, mul_sum, sum_mul]
  apply sum_swap_ends
  intro r b j
  dsimp only [entry]
  by_cases hr : m < r
  · simp [htop r hr]
  by_cases hj : j ≤ r.val
  · by_cases hD : r.val-j ≤ D
    · have ex : (X-C z)^m.val * (X-C z)^(D-(r.val-j)) =
          (X-C z)^D * (X-C z)^j * (X-C z)^(m.val-r.val) := by
        simp only [← pow_add]
        congr 1
        omega
      rw [map_mul]
      linear_combination (c r b * C ((w^p)^b.val) * C (band K D j r.val) *
        C (D.choose j : K) * (X-C w)^(D-j)) * ex
    simp [band,hj,Nat.choose_eq_zero_of_lt (show D < r.val-j by omega)]
  simp [band,hj]

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


/-! Column independence through N-1 controls twice as many Taylor orders
by propagation along the binomial band. -/
variable {L : ℕ}
lemma recover [CharP K p] (hp : p.Prime) (hN : N ≤ D) (hd : D+N < p)
    {z : K} (c : Fin L → Fin B → K[X]) (m : Fin L)
    (htop : ∀ r : Fin L, m < r → ∀ b, c r b = 0)
    {k t : ℕ} (hk : k < N) (ht : m.val-D+2*k < t)
    (hrow : ∀ j b, (X-C z)^t ∣ (X-C z)^j * row z D c m j b) :
    ∀ b r, (X-C z)^(k+1) ∣ entry z c m r b := by
  intro b
  refine shift_all hp m _ (min m.val k) D (m.val-D) (fun r => entry z c m r b)
    (by omega) (by omega) (by omega) ?_ ?_
  · intro r hr
    rcases hr with h|h
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : k+1 ≤ m.val-r.val)) _
    simp [entry,htop r (show m < r from h)]
  intro j hj
  let i := m.val-D+j
  have h := dvd_trans (pow_dvd_pow (X-C z) (show i+(k+1) ≤ t by dsimp [i]; omega)) (hrow i b)
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero z))] at h
  exact h

lemma local_order [CharP K p] (hp : p.Prime) (hN : N ≤ D) (hD : D+2*N ≤ p) (hpos : 0 < N)
    (hi : PaleyPair.PoleIndependent S p N B) {z : K} (hz : z ∈ S)
    (c : Fin (D+N) → Fin B → K[X]) (m : Fin (D+N))
    (htop : ∀ r, m < r → ∀ b, c r b = 0)
    (h : ∀ w ∈ S, (X-C z)^p ∣ ∑ r, ∑ b, c r b * C ((w^p)^b.val) * hasseDeriv r.val (pair D z w))
    (b₀ : Fin B) : (X-C z)^(N-(m.val-D)) ∣ c m b₀ := by
  let U : K[X] := X-C z
  let A := fun j b => U^j * row z D c m j b
  have hD' : D+N < p := by omega
  have step : ∀ t ≤ 2*N-(m.val-D)-1, ∀ j b, U^t ∣ A j b := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have hprev : ∀ j b, U^t ∣ A j b := ih (by omega)
      choose W hW using hprev
      have hne : U^t ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero z)
      have hbig : ∀ j, N ≤ j → ∀ b, (W j b).eval z = 0 := by
        intro j hj b
        have hhigh : U^(t+1) ∣ A j b := by
          by_cases hgt : t < j
          · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _
          have hr : ∀ r, U^(t-j+1) ∣ entry z c m r b :=
            recover hp hN hD' c m htop (k:=t-j) (t:=t) (by omega) (by omega) (ih (by omega)) b
          rw [show t+1=j+(t-j+1) by omega, pow_add]
          exact mul_dvd_mul_left _ (dvd_sum fun r _ => dvd_mul_of_dvd_right (hr r) _)
        rw [pow_succ, hW, mul_dvd_mul_iff_left hne] at hhigh
        exact dvd_iff_isRoot.mp hhigh
      have hval : ∀ w ∈ S, ∑ j ∈ range (D+1), ∑ b : Fin B,
          (W j b).eval z * ((z-w)^(D-j) * ((D.choose j : K) * (w^p)^b.val)) = 0 := by
        intro w hw
        have hpoly : U ∣ ∑ j ∈ range (D+1), ∑ b : Fin B,
            W j b * ((X-C w)^(D-j) * C ((D.choose j : K) * (w^p)^b.val)) := by
          apply (mul_dvd_mul_iff_left hne).mp
          rw [← pow_succ]
          have hh := normalize z w c m htop hD (h w hw)
          change U^(2*N) ∣ ∑ j ∈ range (D+1), ∑ b : Fin B,
            A j b * ((X-C w)^(D-j) * C ((D.choose j : K) * (w^p)^b.val)) at hh
          simp only [hW, mul_assoc, ← mul_sum] at hh
          exact (pow_dvd_pow U (by omega : t+1 ≤ 2*N)).trans hh
        have hz' : (∑ j ∈ range (D+1), ∑ b : Fin B,
            W j b * ((X-C w)^(D-j) * C ((D.choose j : K) * (w^p)^b.val))).eval z = 0 :=
          dvd_iff_isRoot.mp hpoly
        simpa only [eval_finsetSum,eval_mul,eval_pow,eval_sub,eval_X,eval_C] using hz'
      have hv (w : K) (hw : w ∈ S) := hval w hw
      simp only [sum_range_succ, hbig D hN,zero_mul,sum_const_zero,add_zero] at hv
      have hout := scalar_columns hp (show D < p by omega) hN hi hz (fun j b => (W j b).eval z) hbig hv
      intro j b
      rw [pow_succ, hW, mul_dvd_mul_iff_left hne]
      exact dvd_iff_isRoot.mpr (hout j b)
  have hf := recover hp hN hD' c m htop (k:=N-(m.val-D)-1)
    (by omega) (by omega) (step _ le_rfl) b₀ m
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N-(m.val-D))] at hf
  simpa only [entry,Nat.sub_self,pow_zero,one_mul] using hf

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open Polynomial.Bivariate PaleyCurve
def Fits (p : ℕ) (S : Finset K) (a b : ℕ) : Prop :=
  ∃ F : K[X][Y], F ≠ 0 ∧ xdeg F ≤ a ∧ F.natDegree ≤ b ∧
    ∀ z ∈ S, F.evalEval z (z^p) = 0

theorem rectangle [CharP K p] [Fact p.Prime] (hp : 1301 ≤ p)
    (hd : 2*d=p+1) (hn : D=d+1) (hc : D ≤ S.card)
    {ε : K → K} (hs : ∀ t ∈ S, ε t * ε t = 1)
    (he : ∀ t ∈ S, ∀ z ∈ S, (t-z)^d = ε t * ε z * (t^p-z^p)^d)
    (hmarg : margin p D A B) (ha : 0 < A) (hb : D+2*(2*A) ≤ p) :
    Fits p S (2*A) B := by
  classical
  by_contra hno
  have hi : PaleyPair.PoleIndependent S p (2*A) (B+1) := by
    apply PaleyPair.independent_of_no_curve
    intro F hX hY hz
    exact of_not_not fun hf => hno ⟨F,hf,hX,hY,hz⟩
  obtain ⟨c,hc0,hdeg,h⟩ := relation hp hd hn hc hs he hmarg ha
  let T := univ.filter (fun r => ∃ j, c r j ≠ 0)
  have ht : T.Nonempty := by
    by_contra ht'
    apply hc0
    funext r j
    exact of_not_not fun hz => ht' ⟨r,mem_filter.mpr ⟨mem_univ _,j,hz⟩⟩
  let m := T.max' ht
  obtain ⟨b,hne⟩ := (mem_filter.mp (show m ∈ T from max'_mem _ _)).2
  have htop : ∀ r, m < r → ∀ j, c r j = 0 := by
    intro r hr j
    exact of_not_not fun h' => (not_le.mpr hr)
      (le_max' T r (mem_filter.mpr ⟨mem_univ _,j,h'⟩))
  have hv := multiplicity_count (S:=S) hne
    (fun z hz => local_order Fact.out (by omega) hb (by omega) hi hz c m htop (h z hz) b)
  have hdg := hdeg m b
  unfold room at hdg
  have := Nat.mul_le_mul_right (2*A-(m.val-D)) (show D-2 ≤ S.card by omega)
  rw [Nat.mul_comm (D-2)] at this
  omega

lemma budgets (hp : 1301 ≤ p) (hd : 2*D=p+3) :
    margin p D 9 17 ∧ margin p D 10 14 ∧ margin p D 12 11 ∧
    margin p D 15 9 ∧ margin p D 18 8 ∧ margin p D 24 7 ∧
    (p ≤ 1341 → margin p D 23 7) := by
  let t := D-652
  have h₁ : D = t+652 := by dsimp [t]; omega
  have h₂ : p = 2*t+1301 := by omega
  rw [h₁,h₂]
  simp only [margin,show t+652-2=t+650 by omega]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (intro h; nlinarith) | nlinarith

end PrimeTail
end

/-! Sharpen the line estimate at the prime endpoint. The chart construction
is the one in PaleyCliqueOrbits.Lift, with the stronger moment bound below. -/
noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyNeighbors PaleyChart PaleyEdge
variable {K : Type*} [Field K] {S T A V : Finset K} {q h : ℕ}

lemma tight (B : Neighbors T A V q h) (hq : 1301 ≤ q) :
    14*(A.card+1)+223 ≤ q := by
  have hs : 72*Nat.sqrt q ≤ q+1296 := by
    have ht := Nat.sqrt_le q
    zify at ht ⊢
    nlinarith [sq_nonneg ((Nat.sqrt q : ℤ)-36)]
  have ha := B.cap.many (by omega)
  have hc := B.card
  have hv : 2*(q:ℤ) ≤ 5*(V.card:ℤ) := by omega
  have ht : 0 < (V.card:ℤ) := by omega
  have hm := B.moment 18 1 2 (Or.inl le_rfl) (by decide) (by decide)
  norm_num at hm
  have hs' : 72*(Nat.sqrt q:ℤ) ≤ (q:ℤ)+1296 := by omega
  have hq' : 1301 ≤ (q:ℤ) := by omega
  have hn : 14*((A.card:ℤ)+1)+223 ≤ q := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [hm,hv,mul_le_mul_of_nonneg_right hs' ht.le,
      mul_le_mul_of_nonneg_right hq' ht.le, ht, Nat.cast_nonneg (α:=ℤ) (Nat.sqrt q)]
  omega

variable [DecidableEq K]

theorem normalize_prime (B : Base T q h) (h2 : (2:K) ≠ 0) (hq : 1301 ≤ q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hc : q + q % 4 = 2 * S.card)
    (hi : ∀ z ∈ S, (z^q)^q = z)
    (hp : ∀ z ∈ S, ∀ w ∈ S, (z-w)^(h+1) = (z^q-w^q)^(h+1))
    (hn : (core q S).card+1 < h+1) {U : Finset K}
    (hU : U ⊆ S) (hf : ∀ z ∈ U, z^q = z) :
    14*(U.card+1)+223 ≤ q := by
  classical
  let A := S.filter (fun z => z^q = z)
  let V := S.filter (fun z => ¬ z^q = z)
  have hal (z : K) (hz : z ∈ A) : z ∈ S ∧ z^q=z := by simpa only [A,mem_filter] using hz
  have hvl (z : K) (hz : z ∈ V) : z ∈ S ∧ z^q≠z := by simpa only [V,mem_filter] using hz
  have hcard : A.card + V.card = S.card := card_filter_add_card_filter_not (fun z => z^q = z)
  have hmiss : q % 4 + 1 < 2 * V.card := by
    change A.card + 1 < h+1 at hn
    have := B.half
    omega
  have hnbr : Neighbors T A V q h := by
    refine ⟨B,h2,by omega,hpow,Or.inr ⟨by omega,hmiss⟩,?_,?_,?_,?_,?_,?_⟩
    · intro z hz
      exact (B.fix z).mpr (hal z hz).2
    · exact card_pos.mp (by omega)
    · exact fun z hz => (hvl z hz).2.symm
    · exact fun z hz => hi z (hvl z hz).1
    · intro v hv t ht
      have hw := hp t (hal t ht).1 v (hvl v hv).1
      rw [(hal t ht).2] at hw
      exact hw
    · exact fun v hv w hw => hp v (hvl v hv).1 w (hvl w hw).1
  have hUA : U ⊆ A := fun z hz => mem_filter.mpr ⟨hU hz,hf z hz⟩
  have hle := Nat.add_le_add_right (card_le_card hUA) 1
  have := tight hnbr hq
  omega

variable {ε : K → K}

theorem subset_prime (σ : K →+* K) (hσ : ∀ z : K, σ z = z^q)
    (B : Base T q h) (h2 : (2:K) ≠ 0) (hq : 1301 ≤ q)
    (hpow : ∀ t : K, (X-C t)^q = X^q-C (t^q))
    (hc : q + q % 4 + 2 = 2 * S.card)
    (hi : ∀ z ∈ S, (z^q)^q = z)
    (hε : ∀ z ∈ S, ε z * ε z = 1)
    (hp : ∀ z ∈ S, ∀ w ∈ S, (z-w)^(h+1) = ε z*ε w*(z^q-w^q)^(h+1))
    (hn : ¬ Rich S q (h+1)) {U : Finset K}
    (hU : U ⊆ S) (hf : Fractional U q) : 14*U.card+223 ≤ q := by
  classical
  by_cases hsmall : U.card ≤ 3
  · omega
  obtain ⟨a,b,c,f,hd,_,hF⟩ := hf
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < U.card by omega)
  have hcu := card_erase_add_one he
  have hcs := card_erase_add_one (hU he)
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (U.erase e).card by omega)
  obtain ⟨hu',hu⟩ := mem_erase.mp hu
  obtain ⟨hv',hv⟩ := mem_erase.mp hv
  have hE (z : K) (hz : z ∈ U) : σ z*(c*z+f) = a*z+b := by
    rw [hσ]; exact hF _ hz
  let g := coord e u v
  have hg (z : K) (hz : z ≠ e) :
      (g z)^q = g z ↔ σ z*(c*z+f) = a*z+b := by
    rw [← hσ]
    exact coord_fixed σ (hE _ he) hd (hE _ hu) (hE _ hv) hu' hv' huv.symm hz
  let I := (S.erase e).image g
  let J := (U.erase e).image g
  have hcard : J.card+1 = U.card := by
    unfold J g
    rw [card_image_of_injective _ (coord_injective e huv)]
    exact hcu
  have hsize : q + q % 4 = 2 * I.card := by
    unfold I g
    rw [card_image_of_injective _ (coord_injective e huv)]
    omega
  have hJI : J ⊆ I := image_subset_image (erase_subset_erase e hU)
  have hσ2 (z : K) (hz : z ∈ S) : σ (σ z) = z := by rw [hσ,hσ,hi z hz]
  have hp' (z : K) (hz : z ∈ S) (w : K) (hw : w ∈ S) :
      (z-w)^(h+1) = ε z*ε w*(σ z-σ w)^(h+1) := by
    rw [hσ,hσ,hp z hz w hw]
  rw [← hcard]
  refine normalize_prime B h2 hq hpow hsize ?_ ?_ ?_ hJI ?_
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    rw [← hσ,← hσ]
    exact coord_double σ (hσ2 _ (hU he)) (hσ2 _ (hU hu)) (hσ2 _ (hU hv))
      (hσ2 _ (mem_erase.mp hz).2)
  · intro t ht y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [← hσ,← hσ]
    exact coord_pow σ hε hp' (hU he) (hU hu) (hU hv) hu' hv'
      (mem_erase.mp hz).2 (mem_erase.mp hw).2 (mem_erase.mp hz).1 (mem_erase.mp hw).1
  · exact lt_of_not_ge (fun hge =>
      hn ⟨e,hU he,u,hU hu,v,hU hv,hu',hv',huv,hge⟩)
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact (hg z (mem_erase.mp hz).1).mpr (hE _ (mem_erase.mp hz).2)

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open PaleyCurve.Signed Polynomial.Bivariate

def charge (j : ℕ) := if j ≤ 5 then 77*j else if j = 6 then 468 else 553

def capacity (p j : ℕ) := charge j + (p-1301)*j/14

theorem narrow (h : 1301 ≤ p) {e M : ℕ} (h₂ : 2 ≤ e) (ht : e ≤ 7)
    (hm : capacity p e < M) : Width e M ((p-1)/2) := by
  interval_cases e
  · norm_num [capacity,charge] at hm
    refine ⟨18,0,by omega,?_⟩
    rw [show contact 2 0 18 = 1279 by decide, show len 2 0 18 = 72 by decide]
    omega
  · norm_num [capacity,charge] at hm
    refine ⟨18,0,by omega,?_⟩
    rw [show contact 3 0 18 = 1823 by decide, show len 3 0 18 = 105 by decide]
    omega
  · norm_num [capacity,charge] at hm
    refine ⟨18,1,by omega,?_⟩
    rw [show contact 4 1 18 = 2438 by decide, show len 4 1 18 = 140 by decide]
    omega
  · norm_num [capacity,charge] at hm
    refine ⟨18,1,by omega,?_⟩
    rw [show contact 5 1 18 = 2883 by decide, show len 5 1 18 = 170 by decide]
    omega
  · norm_num [capacity,charge] at hm
    refine ⟨19,0,by omega,?_⟩
    rw [show contact 6 0 19 = 3470 by decide, show len 6 0 19 = 204 by decide]
    omega
  · norm_num [capacity,charge] at hm
    refine ⟨19,0,by omega,?_⟩
    rw [show contact 7 0 19 = 3826 by decide, show len 7 0 19 = 231 by decide]
    omega

def Supported (S : Finset K) (p : ℕ) : Prop :=
  ∀ (F : K[X][Y]) (T : Finset K), T ⊆ S → Irreducible F →
    PaleyCurve.xdeg F = 1 → F.natDegree = 1 →
    (∀ z ∈ T, F.evalEval z (z^p) = 0) → 14*T.card + 223 ≤ p

def Bound (S : Finset K) (p : ℕ) : Prop :=
  ∀ (F : K[X][Y]) (T : Finset K) (e : ℕ), T ⊆ S → Irreducible F →
    PaleyCurve.xdeg F = e → F.natDegree = e → 0 < e → e ≤ 7 →
    (∀ z ∈ T, F.evalEval z (z^p) = 0) → T.card ≤ capacity p e

theorem bound [CharP K p] [Fact p.Prime] [IsAlgClosed K]
    (hp : 1301 ≤ p) (hd : 2*d=p+1) (ht : ∀ z ∈ S, (z^p)^p=z)
    {ε : K → K} (hs : ∀ z ∈ S, ε z * ε z = 1)
    (he : ∀ z ∈ S, ∀ w ∈ S, (z-w)^d = ε z * ε w * (z^p-w^p)^d)
    (hl : Supported S p) : Bound S p := by
  intro F T e hT hF hu hv he' heb hm
  by_cases h₁ : e=1
  · rw [h₁] at hu hv ⊢
    have := hl F T hT hF hu hv hm
    norm_num [capacity,charge]
    omega
  have ha : e^2+e^2 ≤ capacity p e := by
    unfold capacity
    have : e^2+e^2 ≤ charge e := by interval_cases e <;> decide
    omega
  rw [← Fintype.card_coe, ← card_univ]
  refine PaleyShift.Boundary.curve_limit (p:=p) (m:=1) (d:=d)
    (x:=fun z : T => z.val) (ε:=fun z : T => ε z.val)
    hF hu hv he' (by omega) (by rw [pow_one];omega) Subtype.val_injective ?_
    (by rwa [pow_one]) (fun i => hs _ (hT i.2)) ?_ ?_ ha
    (fun e1 => (h₁ e1).elim) ?_
  · intro i
    rw [pow_add,pow_one,pow_mul]
    exact ht _ (hT i.2)
  · intro i j
    rw [pow_one]
    exact he _ (hT i.2) _ (hT j.2)
  · intro z _
    rw [pow_one]
    exact hm z z.2
  intro M _ he2 hM
  rw [pow_one]
  exact narrow hp he2 heb hM

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open Polynomial.Bivariate PaleyCurve
open scoped Classical
variable {T : Finset K} {F G : K[X][Y]} {t j x y u v w : ℕ}

/-- Count the original marked points incident with a component. -/
def hits (p : ℕ) (S : Finset K) (F : K[X][Y]) := PaleyRows.rowZeros S id (fun z => z^p) F

lemma inc {z : K} : z ∈ hits p S F ↔ z ∈ S ∧ F.evalEval z (z^p) = 0 := PaleyRows.mem_rowZeros
lemma sub_hits : hits p S F ⊆ S := fun _ h => (inc.mp h).1

lemma deg_add (hf : F ≠ 0) (hg : G ≠ 0) :
    xdeg (F*G) = xdeg F + xdeg G := PaleyRows.xdeg_mul hf hg

lemma deg_le (hg : G ≠ 0) (hfg : F ∣ G) :
    xdeg F ≤ xdeg G ∧ F.natDegree ≤ G.natDegree := by
  obtain ⟨H,rfl⟩ := hfg
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hg
  rw [deg_add ha hb,natDegree_mul ha hb]
  omega

lemma forced (hf : Irreducible F) (hv : 0 < F.natDegree)
    (h : ∀ z ∈ S, G.evalEval z (z^p) = 0)
    (hl : F.natDegree*xdeg G + G.natDegree*xdeg F < (hits p S F).card) : F ∣ G := by
  apply divides_of_many hf hv.ne' (s:=hits p S F)
    (x:=id) (y:=fun z => z^p) Function.injective_id.injOn _ _ hl
  · exact fun _ hz => (inc.mp hz).2
  exact fun _ hz => h _ (sub_hits hz)

lemma crossing (hf : Irreducible F) (hv : 0 < F.natDegree) (hg : Fits p S x y)
    (hout : x < xdeg F ∨ y < F.natDegree) :
    (hits p S F).card ≤ F.natDegree*x+y*xdeg F := by
  obtain ⟨G,hG,hx,hy,h⟩ := hg
  by_contra! hh
  have hm := forced hf hv h (lt_of_le_of_lt (Nat.add_le_add
    (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_right _ hy)) hh)
  have := deg_le hG hm
  omega

lemma loss (hg : G ≠ 0) (he : ∀ z ∈ S, G.evalEval z (z^p) = 0)
    (hfg : F ∣ G) :
    Fits p (S \ hits p S F) (xdeg G-xdeg F) (G.natDegree-F.natDegree) := by
  obtain ⟨H,rfl⟩ := hfg
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hg
  rw [deg_add ha hb,natDegree_mul ha hb]
  refine ⟨H,hb,by omega,by omega,?_⟩
  intro z hz
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
  have hh := he z hs
  rw [evalEval_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left fun h => hn (inc.mpr ⟨hs,h⟩)

lemma Fits.weaken (h : Fits p S x y) (hx : x ≤ u) (hy : y ≤ v) : Fits p S u v := by
  obtain ⟨G,hG,h₁,h₂,hm⟩ := h
  exact ⟨G,hG,h₁.trans hx,h₂.trans hy,hm⟩

lemma weighted {a b : ℕ} (h : Fits p S x y)
    (hb : ∀ F : K[X][Y], Irreducible F → xdeg F ≤ x → F.natDegree ≤ y →
      (hits p S F).card ≤ a*xdeg F + b*F.natDegree) :
    S.card ≤ a*x + b*y := by
  obtain ⟨G,hG,hx,hy,he⟩ := h
  have hh : hits p S G = S := Subset.antisymm sub_hits fun _ hz => inc.mpr ⟨hz,he _ hz⟩
  rw [← hh]
  refine le_trans (PaleyRows.card_rowZeros (D:=a) (L:=b) hG ?_)
    (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
  intro F hF hfg
  have := deg_le hG hfg
  exact hb F hF (this.1.trans hx) (this.2.trans hy)

def Light (p : ℕ) (S : Finset K) (w : ℕ) : Prop :=
  ∀ F : K[X][Y], Irreducible F → 0 < F.natDegree → xdeg F = F.natDegree →
    (hits p S F).card ≤ w*F.natDegree

lemma Light.sub (h : Light p S w) (hst : T ⊆ S) : Light p T w := by
  refine fun G hG h₁ h₂ => le_trans (card_le_card ?_) (h G hG h₁ h₂)
  intro z hz
  obtain ⟨hz, he⟩ := inc.mp hz
  exact inc.mpr ⟨hst hz,he⟩

def Periodic (S : Finset K) (p : ℕ) : Prop := ∀ z ∈ S, (z^p)^p=z

lemma alt [CharP K p] [Fact p.Prime] (hs : Periodic S p) (hl : Light p S w)
    (hf : Irreducible F) :
    (hits p S F).card ≤
      if xdeg F = 0 ∨ F.natDegree = 0 then xdeg F+F.natDegree
      else if xdeg F = F.natDegree then w*F.natDegree else xdeg F^2 + F.natDegree^2 := by
  have hy : Function.Injective (fun z : K => z^p) := (frobenius K p).injective
  by_cases hx : xdeg F = 0
  · rw [ite_eq_left (Or.inl hx),hx,zero_add]
    exact PaleyRows.card_rowZeros_y hy.injOn hf.ne_zero hx
  by_cases hv : F.natDegree = 0
  · rw [ite_eq_left (Or.inr hv),hv,add_zero]
    exact PaleyRows.card_rowZeros_x Function.injective_id.injOn hf.ne_zero hv
  rw [ite_eq_right (not_or.mpr ⟨hx,hv⟩)]
  split
  · exact hl F hf (Nat.pos_of_ne_zero hv) (by assumption)
  next hne =>
    by_contra! hb
    exact hne (PaleyDense.balanced (x:=id) (y:=fun z : K => z^p)
      (s:=hits p S F) Function.injective_id.injOn (frobenius K p) (fun _ _ => rfl)
      (fun _ hz => hs _ (sub_hits hz)) hf (fun _ hz => (inc.mp hz).2) hb).1

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open Polynomial.Bivariate PaleyCurve
open scoped Classical
variable {T : Finset K} {F G : K[X][Y]} {t j x y u v w : ℕ}

def wide (p : ℕ) := if p ≤ 1341 then 46 else 48

inductive Shape (p : ℕ) : ℕ → ℕ → Prop where
  | mid : Shape p 20 14
  | top : Shape p 18 17
  | diag : Shape p 24 11
  | thin : Shape p 30 9
  | slim : Shape p 36 8
  | last : Shape p (wide p) 7

def Plan (p : ℕ) (S : Finset K) (t j : ℕ) : Prop :=
  ∀ {x y}, Shape p x y → x+y ≤ t →
     j ≤ x ∧ j ≤ y ∧ Fits p S (x-j) (y-j)

lemma Plan.less (h : Plan p S t j) {t' : ℕ} (hle : t' ≤ t) : Plan p S t' j :=
  fun a b => h a (b.trans hle)

lemma peel (h : Plan p S t j) (hn : ¬ Light p S (t-2*j)) :
    ∃ (F : K[X][Y]) (e : ℕ), Irreducible F ∧ xdeg F = e ∧ F.natDegree = e ∧ 0 < e ∧
      Plan p (S \ hits p S F) t (j+e) := by
  unfold Light at hn
  push Not at hn
  obtain ⟨F,hf,hv,he,hm⟩ := hn
  refine ⟨F, F.natDegree,hf,he,rfl,hv,?_⟩
  intro x y hxy ht
  obtain ⟨hx,hy,G,hg,hu,hw,hh⟩ := h hxy ht
  have hs : xdeg G+G.natDegree ≤ t-2*j := by omega
  have hd := forced hf hv hh (lt_of_le_of_lt (by
    rw [he, Nat.mul_comm F.natDegree,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hs) hm)
  obtain ⟨h₁,h₂⟩ := deg_le hg hd
  exact ⟨by omega,by omega,(loss hg hh hd).weaken (by omega) (by omega)⟩

/-- Two degree tests used after removing the high-incidence components. -/
def raw (w u v : ℕ) :=
  if u=0 ∨ v=0 then u+v else if u=v then w*v else u^2+v^2

def cut (x y u v b : ℕ) :=
  if x < u ∨ y < v then min b (v*x+y*u) else b

lemma cut_le (hf : Irreducible F) (hv : 0 < F.natDegree)
    (hg : Fits p S x y) {r : ℕ} (hr : (hits p S F).card ≤ r) :
    (hits p S F).card ≤ cut x y (xdeg F) F.natDegree r := by
  unfold cut
  split
  · exact le_min hr (crossing hf hv hg (by assumption))
  exact hr

def slope (x : ℕ) := max 1 (x-1)
def remCost (w x y : ℕ) :=
  if x=0 ∨ y=0 then x+y
  else if y ≤ x then slope x*x+(w-slope x)*y else (w-slope y)*x+slope y*y

lemma scalar (ht : 3 ≤ w) (hx : 2*x ≤ w) (hu : u ≤ x) (hv : v ≤ x) :
    raw w u v ≤ slope x*u+(w-slope x)*v := by
  have h1 : 1 ≤ slope x := by unfold slope; omega
  have h2 : 1 ≤ w-slope x := by unfold slope; omega
  unfold raw
  split
  · exact Nat.add_le_add (Nat.le_mul_of_pos_left _ h1) (Nat.le_mul_of_pos_left _ h2)
  next hn =>
    split
    next he => rw [he,← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    next _ =>
      have h3 : x-1 ≤ slope x := by unfold slope;omega
      have h4 : x+1 ≤ w-slope x := by unfold slope;omega
      have hp : 1 ≤ v := by omega
      have hxv : v^2+x ≤ (x+1)*v := by
        zify at hp hv ⊢
        nlinarith [mul_nonneg (show (0:ℤ) ≤ x-v by omega) (show (0:ℤ) ≤ v-1 by omega)]
      nlinarith only [hxv,hu,Nat.mul_le_mul_right u (show u ≤ slope x+1 by omega),
        Nat.mul_le_mul_right v h4]

lemma remainder [CharP K p] [Fact p.Prime] (hs : Periodic S p) (hl : Light p S w)
    (h : Fits p S x y) (ht : 3 ≤ w) (hx : 2*x ≤ w) (hy : 2*y ≤ w) :
    S.card ≤ remCost w x y := by
  unfold remCost
  split
  next hz =>
    simpa using weighted (a:=1) (b:=1) h (fun G hG hu hv => by
      have he := alt hs hl hG
      rw [ite_eq_left (by omega : xdeg G = 0 ∨ G.natDegree = 0)] at he
      simpa using he)
  next _ =>
    split
    next he => exact weighted h (fun G hG hu hv =>
      (alt hs hl hG).trans (scalar ht hx hu (hv.trans he)))
    next he =>
      apply weighted h
      intro G hG hu hv
      have hh := scalar ht hy hv (hu.trans (by omega))
      rw [add_comm] at hh
      have heq (a b : ℕ) : raw w a b = raw w b a := by
        unfold raw
        by_cases ee : a=b
        · rw [ee]
        simp only [or_comm,ee,Ne.symm ee,↓reduceIte,add_comm]
      rw [heq] at hh
      exact (alt hs hl hG).trans hh

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open Polynomial.Bivariate PaleyCurve
open scoped Classical
variable {T : Finset K} {F G : K[X][Y]} {t j x y u v w : ℕ}

def loop (n : ℕ) (P : ℕ → Bool) := (List.range (n+1)).all P

lemma pass {n i : ℕ} {P : ℕ → Bool} (h : loop n P = true) (hi : i ≤ n) : P i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (by omega))

def small (j : ℕ) := [556,489,426,367,312,262,221,185,152,122,82,13][j]?.getD 0
def medium (j : ℕ) := [556,489,426,367,312,262,221,157,28][j]?.getD 0
def big (p j : ℕ) := [556,489,426,368,315,266,wide p + 136,41][j]?.getD 0

def price (j u v : ℕ) :=
  if v=0 then u else cut (18-j) (17-j) u v
    (cut (24-j) (11-j) u v (raw (35-2*j) u v))

def ax (j : ℕ) := (20-j)/2-2
def ay (j : ℕ) := 35-2*j-ax j

def crossTest (j u v : ℕ) : Bool :=
  if u ≤ (20-j)/2 then decide (price j u v ≤ ax j*u + ay j*v)
  else decide (price j u v + remCost (35-2*j) (20-j-u) (14-j-v) ≤ small j)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem crossing_budget : loop 9 (fun i => loop (20-i) (fun a =>
    loop (14-i) (crossTest i a))) = true := by decide +kernel

lemma price_le [CharP K p] [Fact p.Prime] (hper : Periodic S p)
    (hplan : Plan p S 35 j) (hl : Light p S (35-2*j)) (hf : Irreducible F) :
    (hits p S F).card ≤ price j (xdeg F) F.natDegree := by
  unfold price
  split
  next hv => exact PaleyRows.card_rowZeros_x Function.injective_id.injOn hf.ne_zero hv
  next hv =>
    exact cut_le hf (Nat.pos_of_ne_zero hv) (hplan .top (by decide)).2.2
      (cut_le hf (Nat.pos_of_ne_zero hv) (hplan .diag (by decide)).2.2 (alt hper hl hf))

lemma main_small [CharP K p] [Fact p.Prime] (hper : Periodic S p)
    (hplan : Plan p S 35 j) (hl : Light p S (35-2*j)) (hj : j ≤ 9) :
    S.card ≤ small j := by
  have htable {u v} (hu : u ≤ 20-j) (hv : v ≤ 14-j) := pass (pass (pass crossing_budget hj) hu) hv
  obtain ⟨_,_,G,hg,hx,hy,he⟩ := hplan .mid (by decide)
  by_cases hbig : ∃ F : K[X][Y], Irreducible F ∧ F ∣ G ∧ (20-j)/2 < xdeg F
  · obtain ⟨F,hf,hfg,hF⟩ := hbig
    obtain ⟨hu,hv⟩ := deg_le hg hfg
    have htab := htable (hu.trans hx) (hv.trans hy)
    simp only [crossTest,ite_eq_right (not_le.mpr hF),decide_eq_true_eq] at htab
    have hh := (loss hg he hfg).weaken (show xdeg G-xdeg F ≤ 20-j-xdeg F by omega)
      (show G.natDegree-F.natDegree ≤ 14-j-F.natDegree by omega)
    have hsub := sdiff_subset (s:=S) (t:=hits p S F)
    have hrem := remainder (fun z hz => hper z (hsub hz)) (hl.sub hsub) hh
      (by omega) (by omega) (by omega)
    have hsum := card_sdiff_add_card_eq_card (show hits p S F ⊆ S from sub_hits)
    have hn := price_le hper hplan hl hf
    omega
  have hlim : ax j*(20-j)+ay j*(14-j) ≤ small j := by interval_cases j <;> decide
  refine le_trans ?_ hlim
  have hh : hits p S G = S := Subset.antisymm sub_hits fun _ hz => inc.mpr ⟨hz,he _ hz⟩
  rw [← hh]
  refine le_trans (PaleyRows.card_rowZeros (D:=ax j) (L:=ay j) hg ?_)
    (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
  intro F hf hfg
  obtain ⟨hu,hv⟩ := deg_le hg hfg
  have htab := htable (hu.trans hx) (hv.trans hy)
  have hle : xdeg F ≤ (20-j)/2 := le_of_not_gt fun hn => hbig ⟨F,hf,hfg,hn⟩
  simp only [crossTest,ite_eq_left hle,decide_eq_true_eq] at htab
  exact le_trans (price_le hper hplan hl hf) htab

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open Polynomial.Bivariate PaleyCurve
open scoped Classical
variable {T : Finset K} {F G : K[X][Y]} {t j x y u v w : ℕ}

lemma flat [CharP K p] [Fact p.Prime] (hper : Periodic S p)
    (hl : Light p S w) (h : Fits p S x y) (hz : x=0 ∨ y=0) :
    S.card ≤ x+y := by
  simpa using weighted (a:=1) (b:=1) h (fun G hG hu hv => by
    have he := alt hper hl hG
    rw [ite_eq_left (by omega : xdeg G = 0 ∨ G.natDegree = 0)] at he
    simpa using he)

lemma column (h : Fits p S x 1) {b : ℕ}
    (h₁ : ∀ F : K[X][Y], Irreducible F → xdeg F ≤ x → F.natDegree = 1 →
      (hits p S F).card ≤ xdeg F + b) :
    S.card ≤ x+b := by
  suffices S.card ≤ 1*x+b*1 by simpa
  apply weighted h
  intro F hf hu hv
  by_cases h : F.natDegree=0
  · rw [h,mul_zero,add_zero,one_mul]
    exact PaleyRows.card_rowZeros_x Function.injective_id.injOn hf.ne_zero h
  have hy : F.natDegree=1 := by omega
  simpa [hy] using h₁ F hf hu hy

def tip35 (u : ℕ) := cut 8 7 u 1 (cut 10 4 u 1 (raw 15 u 1))
lemma tip35_budget : loop 14 (fun u => decide (tip35 u ≤ u + 68)) = true := by decide +kernel
lemma tip35_le [CharP K p] [Fact p.Prime] (hp : Periodic S p)
    (hl : Light p S (35-2*10)) (ha : Plan p S 35 10)
    (hf : Irreducible F) (hv : F.natDegree=1) :
    (hits p S F).card ≤ tip35 (xdeg F) := by
  have h : 0 < F.natDegree := by omega
  have hh := cut_le hf h (ha .top (by decide)).2.2
    (cut_le hf h (ha .mid (by decide)).2.2
    (show (hits p S F).card ≤ raw (35-2*10) (xdeg F) F.natDegree from alt hp hl hf))
  rw [hv] at hh
  exact hh

def tip44 (u : ℕ) := cut 11 10 u 1 (cut 13 7 u 1 (cut 17 4 u 1 (cut 23 2 u 1 (raw 30 u 1))))
lemma tip44_budget : loop 29 (fun u => decide (tip44 u ≤ u + 128)) = true := by decide +kernel
lemma tip44_le [CharP K p] [Fact p.Prime] (hp : Periodic S p)
    (hl : Light p S (44-2*7)) (ha : Plan p S 44 7)
    (hf : Irreducible F) (hv : F.natDegree=1) :
    (hits p S F).card ≤ tip44 (xdeg F) := by
  have h : 0 < F.natDegree := by omega
  have hh := cut_le hf h (ha .top (by decide)).2.2
    (cut_le hf h (ha .mid (by decide)).2.2
    (cut_le hf h (ha .diag (by decide)).2.2
    (cut_le hf h (ha .thin (by decide)).2.2
    (show (hits p S F).card ≤ raw (44-2*7) (xdeg F) F.natDegree from alt hp hl hf))))
  rw [hv] at hh
  exact hh

def tip55 (u : ℕ) := cut 12 11 u 1 (cut 14 8 u 1 (cut 18 5 u 1 (cut 24 3 u 1 (cut 30 2 u 1 (raw 43 u 1)))))
lemma tip55_budget : loop 42 (fun u => decide (u = 14 ∨ tip55 u ≤ u + 142)) = true := by decide +kernel
lemma tip55_le [CharP K p] [Fact p.Prime] (hp : Periodic S p)
    (hl : Light p S (55-2*6)) (ha : Plan p S 55 6)
    (hf : Irreducible F) (hv : F.natDegree=1) :
    (hits p S F).card ≤ tip55 (xdeg F) := by
  have h : 0 < F.natDegree := by omega
  have hh := cut_le hf h (ha .top (by decide)).2.2
    (cut_le hf h (ha .mid (by decide)).2.2
    (cut_le hf h (ha .diag (by decide)).2.2
    (cut_le hf h (ha .thin (by decide)).2.2
    (cut_le hf h (ha .slim (by decide)).2.2
    (show (hits p S F).card ≤ raw (55-2*6) (xdeg F) F.natDegree from alt hp hl hf)))))
  rw [hv] at hh
  exact hh

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open Polynomial.Bivariate PaleyCurve
open scoped Classical
variable {T : Finset K} {F G : K[X][Y]} {t j x y u v w : ℕ}

lemma advance {S : Finset K} {j : ℕ} {l : ℕ} {R : ℕ → ℕ}
    (hlim : ∀ {U : Finset K} {a}, Plan p U t a → a ≤ l)
    (hstep : ∀ {U : Finset K} {a}, U ⊆ S → Plan p U t a → Light p U (t-2*a) → U.card ≤ R a)
    (ha : Plan p S t j) (hl : Light p S w) :
    ∃ i, j ≤ i ∧ i ≤ l ∧ S.card ≤ R i + (i-j)*w := by
  by_cases hc : Light p S (t-2*j)
  · exact ⟨j,le_rfl,hlim ha,le_trans (hstep (Subset.refl S) ha hc) (Nat.le_add_right ..)⟩
  obtain ⟨F,e,hf,hu,hv,hpos,hb⟩ := peel ha hc
  have hsub : S \ hits p S F ⊆ S := sdiff_subset
  have he := hlim hb
  obtain ⟨i,hj,hi,hc⟩ := advance (S:=S \ hits p S F) (j:=j+e) (R:=R) hlim (fun hz => hstep (hz.trans hsub)) hb (hl.sub hsub)
  refine ⟨i,by omega,hi,?_⟩
  have hsum := card_sdiff_add_card_eq_card (show hits p S F ⊆ S from sub_hits)
  have hcap := hl F hf (by omega) (by omega)
  rw [hv, Nat.mul_comm w] at hcap
  rw [show i-j=i-(j+e)+e by omega, Nat.add_mul]
  omega
termination_by l-j
decreasing_by omega

lemma lim35 (ha : Plan p S 35 j) : j ≤ 11 := (ha .diag (by decide)).2.1
lemma lim44 (ha : Plan p S 44 j) : j ≤ 8 := (ha .slim (by decide)).2.1
lemma lim55 (ha : Plan p S 55 j) : j ≤ 7 :=
  (ha .last (by unfold wide; split <;> decide)).2.1

lemma stage35 [CharP K p] [Fact p.Prime] (hp : Periodic S p)
    (ha : Plan p S 35 j) (hl : Light p S (35-2*j)) : S.card ≤ small j := by
  by_cases hj : j ≤ 9
  · exact main_small hp ha hl hj
  have := lim35 ha
  interval_cases j
  · refine column (b:=68) (x:=14) (ha .diag (by decide)).2.2 ?_
    intro F hf hu hv
    exact (tip35_le hp hl ha hf hv).trans (of_decide_eq_true (pass tip35_budget hu))
  · exact flat hp hl (ha .diag (by decide)).2.2 (Or.inr rfl)

lemma rise44 : loop 6 (fun a => loop 11 (fun i => decide
    (a ≤ i → small i + (i-a)*(44-2*a) ≤ medium a))) = true := by decide +kernel
lemma rise55 : loop 5 (fun a => loop 8 (fun i => decide
    (a ≤ i → medium i + (i-a)*(55-2*a) ≤ big 1301 a))) = true := by decide +kernel

lemma stage44 [CharP K p] [Fact p.Prime] (hp : Periodic S p)
    (ha : Plan p S 44 j) (hl : Light p S (44-2*j)) : S.card ≤ medium j := by
  by_cases hj : j ≤ 6
  · obtain ⟨i,hi,hi',hs⟩ := advance (R:=small) lim35
      (fun hsub => stage35 (fun z hz => hp z (hsub hz))) (ha.less (by decide)) hl
    exact hs.trans ((of_decide_eq_true (pass (pass rise44 hj) hi')) hi)
  have := lim44 ha
  interval_cases j
  · refine column (b:=128) (x:=29) (ha .slim (by decide)).2.2 ?_
    intro F hf hu hv
    exact (tip44_le hp hl ha hf hv).trans (of_decide_eq_true (pass tip44_budget hu))
  · exact flat hp hl (ha .slim (by decide)).2.2 (Or.inr rfl)

lemma stage55 [CharP K p] [Fact p.Prime] (hp : Periodic S p)
    (ha : Plan p S 55 j) (hl : Light p S (55-2*j)) : S.card ≤ big p j := by
  by_cases hj : j ≤ 5
  · obtain ⟨i,hi,hi',hs⟩ := advance (R:=medium) lim44
      (fun hsub => stage44 (fun z hz => hp z (hsub hz))) (ha.less (by decide)) hl
    rw [show big p j = big 1301 j by interval_cases j <;> rfl]
    exact hs.trans ((of_decide_eq_true (pass (pass rise55 hj) hi')) hi)
  have hw : wide p = 46 ∨ wide p = 48 := by unfold wide; split <;> simp
  have := lim55 ha
  have hlast := (ha .last (by omega)).2.2
  interval_cases j
  · change S.card ≤ wide p+136
    by_contra! hn
    suffices S.card ≤ (wide p-6)+142 by omega
    refine column hlast ?_
    intro F hf hu hv
    rcases (of_decide_eq_true (pass tip55_budget (show xdeg F ≤ 42 by omega))) with he|he
    · by_contra! hc
      have hq := crossing hf (by omega) (ha .top (by decide)).2.2 (Or.inl (by omega))
      rw [he,hv] at hq
      obtain ⟨_,_,G,hg,hx,hy,hz⟩ := ha .mid (by decide)
      have hd := forced hf (by omega) hz (by rw [he,hv];omega)
      have hsub : S \ hits p S F ⊆ S := sdiff_subset
      have hr := flat (fun z h => hp z (hsub h)) (hl.sub hsub)
        (loss hg hz hd) (Or.inl (by omega))
      have hsum := card_sdiff_add_card_eq_card (show hits p S F ⊆ S from sub_hits)
      omega
    exact (tip55_le hp hl ha hf hv).trans he
  · have hh := flat hp hl hlast (Or.inr rfl)
    change S.card ≤ 41
    omega

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open Polynomial.Bivariate PaleyCurve
open scoped Classical
variable {T : Finset K} {F G : K[X][Y]} {t j x y u v w : ℕ}

lemma step_bound {e : ℕ} (he : j+e ≤ 7) :
    capacity p j + capacity p e ≤ capacity p (j+e) := by
  have h : charge j + charge e ≤ charge (j+e) := by
    unfold charge
    split_ifs <;> omega
  unfold capacity
  rw [Nat.mul_add]
  omega

lemma budget_end (hp : 1301 ≤ p) (hd : 2*D=p+3) (hj : j ≤ 7) :
    big p j + capacity p j < D := by
  interval_cases j <;> norm_num [capacity,charge,big,wide] <;> (try split_ifs) <;> omega

lemma total [CharP K p] [Fact p.Prime] {S : Finset K} {j : ℕ}
    (hp : 1301 ≤ p) (hd : 2*D=p+3) (hper : Periodic S p)
    (hb : Bound S p) (ha : Plan p S 55 j) :
    S.card + capacity p j < D := by
  by_cases hl : Light p S (55-2*j)
  · exact lt_of_le_of_lt (Nat.add_le_add_right (stage55 hper ha hl) _)
      (budget_end hp hd (lim55 ha))
  obtain ⟨F,e,hf,hu,hv,hpos,hc⟩ := peel ha hl
  have hsub : S \ hits p S F ⊆ S := sdiff_subset
  have he := lim55 hc
  have hi := total (S:=S \ hits p S F) (j:=j+e) hp hd
      (fun z hz => hper z (hsub hz)) (fun G T a h => hb G T a (h.trans hsub)) hc
  have hcap := hb F (hits p S F) e sub_hits hf hu hv hpos (by omega)
    (fun _ hz => (inc.mp hz).2)
  have hsum := card_sdiff_add_card_eq_card (show hits p S F ⊆ S from sub_hits)
  have := step_bound (p:=p) he
  omega
termination_by 7-j
decreasing_by omega

theorem no_sparse [CharP K p] [Fact p.Prime] [IsAlgClosed K]
    (hp : 1301 ≤ p) (hd : 2*d=p+1) (hc : d+1 ≤ S.card) (hper : Periodic S p)
    {ε : K → K} (hs : ∀ z ∈ S, ε z * ε z = 1)
    (he : ∀ z ∈ S, ∀ w ∈ S, (z-w)^d = ε z * ε w * (z^p-w^p)^d)
    (hl : Supported S p) : False := by
  have hint : 2*(d+1)=p+3 := by omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := budgets hp hint
  have ha : Plan p S 55 0 := by
    intro x y hxy _
    refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
    rw [Nat.sub_zero,Nat.sub_zero]
    cases hxy
    · exact rectangle hp hd rfl hc hs he h₂ (by decide) (by omega)
    · exact rectangle hp hd rfl hc hs he h₁ (by decide) (by omega)
    · exact rectangle hp hd rfl hc hs he h₃ (by decide) (by omega)
    · exact rectangle hp hd rfl hc hs he h₄ (by decide) (by omega)
    · exact rectangle hp hd rfl hc hs he h₅ (by decide) (by omega)
    · unfold wide
      split
      next hn => exact rectangle hp hd rfl hc hs he (h₇ hn) (by decide) (by omega)
      next _ => exact rectangle hp hd rfl hc hs he h₆ (by decide) (by omega)
  have := total hp hint hper (bound hp hd hper hs he hl) ha
  omega

end PrimeTail
end

noncomputable section
namespace PrimeTail
open Polynomial Finset PaleyMove PaleyPole
variable {K : Type*} [Field K] {p A B N D d : ℕ} {S : Finset K}


open Polynomial.Bivariate PaleyCurve
open scoped Classical
variable {T : Finset K} {F G : K[X][Y]} {t j x y u v w : ℕ}

open PaleyNeighbors PaleyEdge PaleyChart SquareFields
variable {E : Type*} [Field E] [Fintype E]

theorem rich [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (φ : E →+* K) (hp : 1301 ≤ p)
    (ho : Fintype.card E = p^2) (hq : IsPrimePow p)
    (hd : 2*d = p+1) (R : Finset K) (ε : K → K)
    (hN : 2*R.card = p+p % 4+2)
    (hc : ∀ z ∈ R, (z^p)^p = z)
    (hs : ∀ z ∈ R, ε z * ε z = 1)
    (hp' : ∀ z ∈ R, ∀ w ∈ R, (z-w)^d = ε z*ε w*(z^p-w^p)^d) :
    Rich R p d := by
  by_contra hna
  obtain ⟨σ,hσ⟩ := extended_conjugation φ ho hq
  have h₂ : (2:K) ≠ 0 := by
    have hu : (↑(2:ℕ):K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using hu
  have hc' : d+1 ≤ R.card := by omega
  apply no_sparse hp hd hc' hc hs hp'
  intro F U hsub hF hx hy hz
  by_cases hl : 1 < U.card
  · obtain ⟨a,b,c,g,hdet,hden,he⟩ := PaleyMixed.line_mobius (x:=id) (q:=p)
      hF hx hy (frobenius K p).injective hl hz
    obtain ⟨T,B⟩ := base_field φ ho hq.one_lt (d-1) (by omega) σ hσ
    rw [show d = d-1+1 by omega] at hp' hna
    exact subset_prime σ hσ B h₂ hp (by intro z; rw [sub_pow_char, map_pow]) hN.symm hc hs hp' hna
      hsub ⟨a,b,c,g,hdet,fun z h => hden ⟨z,h⟩,fun z h => he ⟨z,h⟩⟩
  omega

theorem transfer {S : Finset E} (φ : E →+* K) [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (hp : 1301 ≤ p) (ho : Fintype.card E = p^2) (hq : IsPrimePow p)
    (hd : 2*d=p+1)
    (hN : 2*S.card = p+p % 4+2)
    (η : E → E) (hη : ∀ z ∈ S, η z * η z = 1)
    (hp' : ∀ z ∈ S, ∀ w ∈ S,
      (z-w)^d = η z*η w*(z^p-w^p)^d) :
    Rich S p d := by
  apply descent φ
  let ε := fun w : K => φ (η (Function.invFun φ w))
  have eps (z : E) : ε (φ z) = φ (η z) := by
    unfold ε
    rw [Function.leftInverse_invFun φ.injective z]
  refine rich φ hp ho hq hd _ ε ?_ ?_ ?_ ?_
  · rwa [card_image_of_injective _ φ.injective]
  · intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    rw [← pow_mul,← pow_two,← ho,← map_pow,FiniteField.pow_card]
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rw [eps,← map_mul,hη _ ha,map_one]
  · intro z hz w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    rw [eps,eps]
    simpa only [map_mul,map_sub,map_pow] using congrArg φ (hp' a ha b hb)

theorem models (hp : p.Prime) (hl : 1301 ≤ p) (ho : Fintype.card E = p^2)
    (hd : 2*d=p+1) : TwoModels E p d := by
  let φ := algebraMap E (AlgebraicClosure E)
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t:=2) hp (by rwa [Nat.card_eq_fintype_card])
  let : CharP (AlgebraicClosure E) p := charP_of_injective_ringHom φ.injective p
  have hq : IsPrimePow p := (isPrimePow_nat_iff _).mpr ⟨p,1,hp,by decide,by simp⟩
  have h : OrbitCompletion.Data E p 1 2 d := ⟨by simpa using ho,le_rfl,by omega,by simpa using hd⟩
  have hm := of_concentration h (by omega)
  simp only [pow_one] at hm
  apply hm
  intro S hs
  obtain ⟨δ,hδ⟩ := outside_point ho (by omega) hs
  obtain ⟨σ,hσ⟩ := conjugation ho hq
  refine ⟨δ,hδ,transfer φ hl ho hq hd ?_ (chartSign p d)
    (fun z _ => chartSign_square hd (period ho z))
    (chartSet_signed (by omega) σ hσ hδ (clique_eq ho hq hd hs.1))⟩
  rw [chartSet_card hδ]
  have := hs.2.2
  omega

end PrimeTail
end

open PaleyEdge OrbitCompletion in
theorem Conjectures.ArxivProblems.PaleyPrimeOrbits : (by
  classical
  exact ∀ p : ℕ, p.Prime → 1301 ≤ p →
    ∀ (E : Type*) [Field E] [Fintype E], Fintype.card E = p^2 →
    let q := p
    let d := (q+1)/2
    let R := fun z : E => ∃ a : E, a^2 = z
    let K := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R (x-y)
    let D := fun u : E =>
      let A := insert u (Finset.univ.filter fun x : E => x^q = x ∧ R (x-u))
      if (-1:E)^d = 1 then insert (u^q) A else A
    let B := fun u : E => (D u).image fun x => (x-u)⁻¹
    let M := fun S T : Finset E =>
      ∃ b c : E, c ≠ 0 ∧ R c ∧ S = T.image (fun x => b+c*x)
    (∃ u : E, u^q ≠ u) ∧ ∀ u : E, u^q ≠ u →
      (∀ S : Finset E, (K S ∧ (∀ T, K T → S ⊆ T → T = S) ∧ 2*S.card = q+q % 4) ↔
        M S (D u) ∨ M S (B u)) ∧
      ∀ f : E → E, Function.Injective f → (∀ x y, R (x-y) → R (f x-f y)) →
        (D u).image f ≠ B u) := by
  intro p hp hl E _ _ ho q d R K D B M
  have hd : 2*d = p+1 := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    unfold d q
    omega
  have hR (t : E) : IsSquare t ↔ Power 2 t := (power_sq t).symm
  have ht (u : E) : turn u 0 1 = fun x => (x-u)⁻¹ := by
    funext x
    simp only [turn,zero_add,one_div]
  have hD (u : E) : direct p d u = D u := by
    ext z
    simp only [direct, extendBy, D]
    split <;> simp only [Finset.mem_insert, block_iff, Finset.mem_filter,
      Finset.mem_univ, true_and] <;> rfl
  have h := PrimeTail.models hp hl ho hd
  simp only [TwoModels, Extremal, IsClique, hR, Copy, curved, ht, hD, Preserves] at h
  exact h
