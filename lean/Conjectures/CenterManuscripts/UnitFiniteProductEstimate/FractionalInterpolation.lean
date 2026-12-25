import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.KummerExtensions

-- RadicalRows

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical
variable {K E ι κ : Type} [Field K] [Field E] [Algebra K E] {ℓ : ℕ}
    {t : κ → ℤ} {j : κ} {a : ι → κ → ℤ} {S : Finset ι} {f : ι → ℤ[X]}
    {n m k e l D : ℕ}

def pt (E : Type) [Field E] (ℓ l n : ℕ) : E := (n:E) / (ℓ:E)^l

def poly (f : ι → ℤ[X]) (z : E) (e : ℕ) (i : ι) := aeval z (hasseDeriv e (f i))

def Vanish (R : Tower ι E ℓ) (S : Finset ι) (f : ι → ℤ[X])
    (a : ι → κ → ℤ) (t : κ → ℤ) (j : κ) (l n m : ℕ) : Prop :=
  ∀ e < m, Moments S (fun i ↦ poly f (pt E ℓ l n) e i * R.X l i ^ n) a t j (m-e)

lemma poly_map (f : ι → ℤ[X]) (z : K) (e : ℕ) (i : ι) :
    algebraMap K E (poly f z e i) = poly f (algebraMap K E z) e i := by
  rw [poly,poly,aeval_algebraMap_apply]

lemma poly_nat (f : ι → ℤ[X]) (n e : ℕ) (i : ι) :
    poly f (n:E) e i = (special f n e i:E) := by
  rw [poly,aeval_def,show (n:E) = algebraMap ℤ E (n:ℤ) by simp,eval₂_at_apply]
  rfl

lemma poly_diff (z : E) (w : Fin k → κ) (i h : ℕ) (b : ι) :
    poly (diffPoly f a t j h w) z i b =
      ((i+h).choose i:E) * (poly f z (i+h) b * ∏ x, (direction t j (a b) (w x):E)) := by
  simp only [poly,diffPoly,map_smul,← LinearMap.comp_apply (hasseDeriv i) (hasseDeriv h),
    hasseDeriv_comp,LinearMap.smul_apply]
  simp only [zsmul_eq_mul,nsmul_eq_mul,Int.cast_prod,map_mul,map_natCast]
  ring

variable {R : Tower ι E ℓ}

lemma Vanish.diff (h : Vanish R S f a t j l n m) (e : ℕ) (w : Fin k → κ) :
    Vanish R S (diffPoly f a t j e w) a t j l n (m-(e+k)) := by
  intro i hi d hd z
  have he := h (i+e) (by omega) (k+d) (by omega) (Fin.append w z)
  replace he := congrArg ((↑((i+e).choose i):E) * ·) he
  rw [mul_zero,mul_sum] at he
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right] at he
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) he
  simp only [poly_diff]
  ring

lemma row_eq (R : Tower ι E ℓ) (S : Finset ι) (f : ι → ℤ[X]) (a : ι → κ → ℤ)
    (t : κ → ℤ) (j : κ) (l n e : ℕ) (w : Fin k → κ) :
    ∑ i ∈ S, algebraMap K E (poly f (pt K ℓ l n) e i *
      ∏ x, (direction t j (a i) (w x):K)) * R.X l i ^ n =
    ∑ i ∈ S, poly f (pt E ℓ l n) e i * R.X l i ^ n *
      ∏ x, (direction t j (a i) (w x):E) := by
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul,poly_map,pt,map_div₀,map_pow,map_natCast,
    map_prod,map_intCast]
  ring

theorem Vanish.split [Fintype ι] [CharZero K] {L : IntermediateField K E}
    (hp : ℓ.Prime) (hμ : ∀ z : E, z^ℓ = 1 → z ∈ L) (hn : ¬ ℓ ∣ n) {b : ι}
    (h : Vanish R (R.keep L l b) f a t j (l+1) n m) :
    Vanish R (R.keep L (l+1) b) f a t j (l+1) n m := by
  intro e he k hk w
  rw [← row_eq (K := K)]
  exact R.split L hp hμ hn l b _ (by rw [row_eq]; exact h e he k hk w)
end Kummer
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalStart

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

lemma initial {β : Type} [Fintype β] {g : Fin J × β → ℤ[X]} {n : ℕ}
    (h : Mixed u univ g (fun b ↦ diff Q.a Q.o b.1) t j (p^r) n m) :
    Vanish Q.R univ (collapse g) (diff Q.a Q.o) t j 0 n m := by
  intro e he k hk w
  have hv := congrArg (algebraMap K (Kv v)) (h e he k hk w)
  rw [Fintype.sum_prod_type,map_sum,map_zero] at hv
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) hv
  simp only [pt,pow_zero,div_one,poly_nat,Q.base,atNode,node,pow_mul,collapse,special,
    map_sum,eval_finsetSum,Int.cast_sum,sum_mul,map_mul,map_pow,
    map_prod,map_intCast]

def count (s : ℕ) (u : Fin (s-1) → K) (L : Fin (s-1) → ℕ)
    (B F : ℝ) (p r J H D C N k : ℕ) : Prop :=
  let A := costAt (p^r) u L 0 (J*(D+1)) (C*limit H D N k:ℕ) B F k N
  2 * (log 5 + 2*A) * (N * (k+(s-1)).choose (s-1) : ℕ) <
    log (C+1:ℝ) * (J*(D+1):ℕ)

theorem auxiliary (h : UnitInput v s u t B δ p r) (hJ : 0 < J)
    (hF : 1 ≤ F) (hL : ∀ i, (L i:ℝ) ≤ F) (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hc : count s u L B F p r J H D C N k) (j : Fin (s-1)) :
    ∃ (c : Fin J × Fin (D+1) → ℤ) (f : Fin J → ℤ[X]) (b : Fin J),
      (∀ i, |(c i:ℝ)| ≤ C) ∧ f = collapse (twist c (family H D)) ∧ f b ≠ 0 ∧
      (∀ i, (f i).natDegree ≤ D) ∧
      ∀ n < N, Vanish Q.R univ f (diff Q.a Q.o) t j 0 n (k+1) := by
  have hs := h.size
  have : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  have : Nonempty (Fin (s-1)) := ⟨⟨0,by omega⟩⟩
  let I := Fin J × Fin (D+1)
  let a := fun z : I ↦ diff Q.a Q.o z.1
  have hb (z : I) (i) : -(Q.o i:ℤ) ≤ a z i ∧ a z i ≤ ((L-Q.o) i:ℤ) := by
    have := Q.box z.1 i
    have := Q.origin i
    simp only [a,diff,Pi.sub_apply]
    omega
  have hF' (z : I) (i) : |(a z i:ℝ)| ≤ F := by
    have h1 := (Nat.cast_le (α := ℝ) |>.mpr (Q.box z.1 i)).trans (hL i)
    have h2 := (Nat.cast_le (α := ℝ) |>.mpr (Q.origin i)).trans (hL i)
    simp only [a,diff,Int.cast_sub,Int.cast_natCast,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (Q.a z.1 i) (α := ℝ),Nat.cast_nonneg (Q.o i) (α := ℝ)]
  have he : boxCost u (L-Q.o) Q.o = boxCost u L 0 := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp [Nat.cast_sub (Q.origin i)]
  obtain ⟨c,hne,hc',hinit⟩ := mixed_initial (N := N) (k := k) (p^r) h.nonzero
    (L-Q.o) Q.o hb hF hF' h.large h.coeff j (family_cleared (κ := Fin J) hH D)
    hC (limit_pos H D N k) (fun _ hn _ hi ↦ rows_bound hH hn hi) (by
      simp only [I,costAt,Fintype.card_prod,Fintype.card_fin,he]
      exact hc)
  obtain ⟨b,hb'⟩ := family_ne H hne
  refine ⟨c,_,b,hc',rfl,hb',fun i ↦ ?_,fun n hn ↦ Q.initial (hinit n hn)⟩
  exact natDegree_sum_le_of_forall_le _ _ (fun l _ ↦ (natDegree_smul_le _ _).trans
    ((block_degree H (Nat.le_of_lt_succ l.isLt)).le.trans (Nat.le_of_lt_succ l.isLt)))
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalEnd

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
namespace Kummer
open Classical

theorem hasse_field {E : Type} [Field E] {f : E[X]} (hf : f ≠ 0) {ι : Type} [Fintype ι] {m : ℕ}
    (z : ι → E) (hz : Function.Injective z)
    (h : ∀ i, ∀ k < m, (hasseDeriv k f).eval (z i) = 0) :
    Fintype.card ι * m ≤ f.natDegree := by
  have h1 (i) : m ≤ f.roots.count (z i) := by
    rw [count_roots,le_rootMultiplicity_iff hf,X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
    exact fun k hk ↦ (taylor_coeff _ _ _).trans (h i k hk)
  by_cases hm : m = 0
  · simp [hm]
  have h2 : univ.image z ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Nat.pos_of_ne_zero hm).trans_le (h1 i)))
  calc
    Fintype.card ι * m = ∑ _i : ι, m := by simp
    _ ≤ ∑ i, f.roots.count (z i) := sum_le_sum (fun i _ ↦ h1 i)
    _ = ∑ x ∈ univ.image z, f.roots.count x := by rw [sum_image hz.injOn]
    _ ≤ ∑ x ∈ f.roots.toFinset, f.roots.count x := sum_le_sum_of_subset_of_nonneg h2
      (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ f.natDegree := by rw [Multiset.toFinset_sum_count_eq]; exact card_roots' _

end Kummer
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

def index (p l i : ℕ) : ℕ := if l = 0 then i else radix p * i + 1

lemma index_inj (p l : ℕ) : Function.Injective (index p l) := by
  intro i j he
  unfold index at he
  split at he
  · exact he
  · exact Nat.eq_of_mul_eq_mul_left (prime p).pos (Nat.add_right_cancel he)

lemma index_coprime (p l i : ℕ) : ¬ radix p ∣ index p (l+1) i := by
  simp only [index,Nat.succ_ne_zero,ite_false,Nat.dvd_add_right (dvd_mul_right (radix p) i)]
  exact (prime p).not_dvd_one

def grid (E : Type) [Field E] (p l i : ℕ) := pt E (radix p) l (index p l i)

lemma grid_inj (E : Type) [Field E] [CharZero E] (p l : ℕ) :
    Function.Injective (grid E p l) := by
  intro i j h
  have hn := (prime p).pos
  unfold grid pt at h
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  exact index_inj p l (Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero l (Nat.cast_ne_zero.mpr hn.ne'))) h))

def At (b : Fin J) (f : Fin J → ℤ[X]) (t : Fin (s-1) → ℤ) (j : Fin (s-1))
    (l N m : ℕ) : Prop :=
  ∀ i < N, Vanish Q.R (Q.R.keep Q.field l b) f (diff Q.a Q.o) t j l (index p l i) m

theorem finish {f : Fin J → ℤ[X]} {b : Fin J} (hf : f b ≠ 0)
    (hd : (f b).natDegree < N*m) (h : Q.At b f t j (Q.last+1) N m) : False := by
  let := completion_charZero v
  letI : Algebra ℤ (Kv v) := Ring.toIntAlgebra _
  let g := (f b).map (algebraMap ℤ (Kv v))
  have hi : Function.Injective (algebraMap ℤ (Kv v)) := by
    intro x y he
    simpa using he
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff hi).mpr hf
  let z (i : Fin N) := grid (Kv v) p (Q.last+1) i.val
  have hz : Function.Injective z := (grid_inj _ _ _).comp Fin.val_injective
  have he : Fintype.card (Fin N) * m ≤ g.natDegree := by
    apply hasse_field hg z hz
    intro i e he
    have hv := h i i.isLt e he 0 (by omega) Fin.elim0
    rw [Q.single b,sum_singleton,Fin.prod_univ_zero,mul_one] at hv
    unfold g
    rw [hasseDeriv_map,eval_map]
    have hh := (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ (Q.R.ne _ _))
    rw [poly,aeval_def] at hh
    exact hh
  unfold g at he
  rw [Fintype.card_fin,natDegree_map_eq_of_injective hi] at he
  exact hd.not_ge he
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalSchwarz

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

open Interpolation
lemma pt_norm (D : Depth v p r) (l i : ℕ) :
    ‖pt (Kv v) (radix p) l i‖ ≤ 1 := (divided_norm D _ _).trans_le (nat_norm _)

lemma grid_gap (D : Depth v p r) (l i j : ℕ) :
    ‖grid (Kv v) p l i - grid (Kv v) p l j‖ = ‖(i:Kv v) - j‖ := by
  unfold grid pt
  rw [← sub_div,divided_norm D]
  cases l with
  | zero => simp [index]
  | succ l =>
    have hn := radix_norm D 1
    rw [pow_one] at hn
    simp only [index,Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_mul,add_sub_add_right_eq_sub,
      ← mul_sub,norm_mul,hn,one_mul]

lemma grid_schwarz (P : Depth v p r) (l : ℕ) {c : ℕ → Kv v} {A ρ ε : ℝ} {z : Kv v}
    (h : Decay c A ρ) (he : 0 ≤ ε)
    (hj : ∀ i < N, ∀ k < m, ‖Interpolation.coeff c (grid (Kv v) p l i) k‖ ≤ ε)
    (hz : ‖z‖ ≤ 1) :
    ‖Interpolation.coeff c z 0‖ ≤
      max (A * ρ^(N*m)) (ε * ‖(N.factorial:Kv v)‖⁻¹ ^ (2*m)) := by
  let := completion_charZero v
  let x := grid (Kv v) p l
  let D := ‖(N.factorial:Kv v)‖⁻¹
  have hp : 0 < ‖(N.factorial:Kv v)‖ := norm_pos_iff.mpr
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
  have hD : 1 ≤ D := one_le_inv₀ hp |>.mpr (nat_norm _)
  have hd : ∀ i ∈ range N, ∀ j ∈ range N, i ≠ j → 1 ≤ ‖x i - x j‖ * D := by
    intro i hi j hj' hij
    rw [← inv_le_iff_one_le_mul₀ (by linarith : 0 < D)]
    unfold D x
    rw [inv_inv,grid_gap P]
    exact gap_factorial (mem_range.mp hi) (mem_range.mp hj') hij
  have hs : SmallJets c (range N) x D (ε * D^(2*m)) (fun _ ↦ m) := by
    intro i hi k hk
    refine (hj i (mem_range.mp hi) k hk).trans (le_trans ?_
      (le_mul_of_one_le_right (mul_nonneg (by positivity)
        (factor_nonneg _ hD _ _ _)) (one_le_pow₀ hD)))
    rw [mul_assoc]
    refine le_mul_of_one_le_right he ?_
    have hf : factor (range N) D x (fun _ ↦ m) i =
        factor (range N) D (fun i : ℕ ↦ (i:Kv v)) (fun _ ↦ m) i := by
      simp only [Interpolation.factor,gap,x,grid_gap P]
    rw [hf]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (factor_lower (Kv v) (mem_range.mp hi) m)
      (pow_nonneg (zero_le_one.trans hD) _))
    unfold D
    rw [← mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
  have hs' := schwarz h hD (by positivity) (fun i _ ↦ pt_norm P _ _) hd hs hz
  simpa only [sum_const,card_range,smul_eq_mul,D] using hs'
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalProject

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}

variable (h : UnitInput v s u t B δ p r)
include h
lemma UnitInput.log_bound (i : Fin (s-1)) :
    ‖logs (s := s) v p r u i‖ ≤ exp (-(loss v p + log (normQ v)/2)) :=
  h.config.radius h.margin (localUnit_val v (h.nonzero i))

lemma UnitInput.coeff_unit : ∃ i, ‖(t i : Kv v)‖ = 1 := by
  obtain ⟨i,hi⟩ := h.primitive.prime_unit h.config.prime
  exact ⟨i,unit_coeff h.config.prime h.config.small hi⟩

theorem UnitInput.project :
    ∃ (j : Fin (s-1)) (l : Fin (s-1) → Kv v), ‖(t j : Kv v)‖ = 1 ∧
      (∑ i, (t i : Kv v) * l i) = 0 ∧
      (∀ i, i ≠ j → l i = logs (s := s) v p r u i) ∧
      (∀ i, ‖logs (s := s) v p r u i - l i‖ ≤ ‖form v p r u t‖) ∧
      (∀ i, ‖l i‖ ≤ exp (-(loss v p + log (normQ v)/2))) := by
  obtain ⟨j,hj⟩ := h.coeff_unit
  let a := logs (s := s) v p r u
  let F := form v p r u t
  let E := F / (t j:Kv v)
  let l := fun i ↦ a i - if i = j then E else 0
  have hE : ‖E‖ = ‖F‖ := by unfold E; rw [norm_div,hj,div_one]
  have hF : ‖F‖ ≤ exp (-(loss v p + log (normQ v)/2)) := by
    exact frequency_le (exp_pos _).le h.log_bound t
  refine ⟨j,l,hj,?_,?_,?_,?_⟩
  · have htj : (t j:Kv v) ≠ 0 := norm_ne_zero_iff.mp (by rw [hj]; exact one_ne_zero)
    simp only [l,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,
      ite_true]
    exact sub_eq_zero.mpr (mul_div_cancel₀ F htj).symm
  · intro i hi
    simp [l,hi,a]
  · intro i
    change ‖a i - (a i - if i = j then E else 0)‖ ≤ ‖F‖
    rw [sub_sub_cancel]
    split
    · exact hE.le
    · rw [norm_zero]; exact norm_nonneg _
  · intro i
    unfold l
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.log_bound i) ?_)
    rw [norm_neg]
    split
    · exact hE.trans_le hF
    · rw [norm_zero]; positivity

lemma UnitInput.denom : ‖((normQ v-1:ℕ):Kv v)‖ = 1 :=
  (Step.reduced h.config h.norm (x := 1) (by simp)).coprime

lemma UnitInput.rad (i : Fin (s-1)) :
    ‖rescale (normQ v-1) (logs (s := s) v p r u) i‖ ≤ UnitFiniteProductEstimate.rad v p := by
  rw [rescale,norm_div,h.denom,div_one]
  exact h.log_bound i

end
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {ι κ : Type} [Fintype ι]
theorem Moments.local_zero {A : Finset κ} {c : κ → Kv v} {a : κ → ι → ℤ} {t : ι → ℤ}
    {j : ι} {m : ℕ} (h : Moments A c a t j m) {l : ι → Kv v}
    (hl : ∑ i, (t i:Kv v) * l i = 0) (hj : (t j : Kv v) ≠ 0) (k : ℕ) (hk : k < m) :
    jet A c a l k = 0 := by
  have hv := h k hk
  have he : ∑ b ∈ A, c b * frequency (direction t j (a b)) l ^ k = 0 := by
    simp only [frequency_power, mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun w _ ↦ by rw [← sum_mul,hv,zero_mul]
  have hs : ∑ b ∈ A, c b * frequency (a b) l ^ k = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero k hj)
    rw [mul_zero,mul_sum]
    refine (sum_congr rfl fun b _ ↦ ?_).trans he
    rw [mul_left_comm,← mul_pow,frequency_on_kernel hl]
  unfold jet
  simp only [← mul_div_assoc,← sum_div]
  exact (congrArg (· / (k.factorial:Kv v)) hs).trans (zero_div _)

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalSeries

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

open Interpolation
variable {S : Finset (Fin J)} {f : Fin J → ℤ[X]} {l n : ℕ}


def freq (i : Fin J) := frequency (diff Q.a Q.o i)
  (rescale (normQ v-1) (logs (s := s) v p r u))
def series (S : Finset (Fin J)) (f : Fin J → ℤ[X]) (D : ℕ) :=
  mixedSeries v p r (normQ v-1) u S f D (diff Q.a Q.o)

lemma poly_formula {E : Type} [Field E] (hf : ∀ i, (f i).natDegree ≤ D)
    (z : E) (e : ℕ) (i : Fin J) :
    poly f z e i = ∑ h ∈ range (D+1), (h.choose e:E) * ((f i).coeff h:E) * z^(h-e) := by
  rw [poly,hasseDeriv_apply,sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le (hf i)),
    map_sum]
  simp [aeval_monomial]

lemma poly_norm (hf : ∀ i, (f i).natDegree ≤ D)
    {z : Kv v} (hz : ‖z‖ ≤ 1) (e : ℕ) (i : Fin J) : ‖poly f z e i‖ ≤ 1 := by
  rw [poly_formula hf]
  refine norm_sum_bound _ zero_le_one fun k _ ↦ ?_
  rw [norm_mul,norm_mul,norm_pow]
  exact mul_le_one₀ (mul_le_one₀ (nat_norm _) (norm_nonneg _) (integral_coeff v _))
    (by positivity) (pow_le_one₀ (norm_nonneg _) hz)

variable (h : UnitInput v s u t B δ p r)
include h

lemma value (l n : ℕ) (i : Fin J) :
    expKv (pt (Kv v) (radix p) l n * Q.freq i) = Q.R.X l i ^ n := by
  have hb : ‖Q.freq i / (radix p:Kv v)^l‖ ≤ rad v p :=
    (divided_norm h.config _ _).trans_le (frequency_le (exp_pos _).le h.rad _)
  rw [pt,div_mul_eq_mul_div,mul_div_assoc,h.config.exp_nat hb,Q.formula]
  rfl

lemma root_norm (l : ℕ) (i : Fin J) : ‖Q.R.X l i‖ = 1 := by
  induction l with
  | zero =>
    rw [Q.base]
    change ‖FinitePlace.embedding v.maximalIdeal _‖ = _
    rw [FinitePlace.norm_embedding_eq,map_pow,unit_of_close v (Q.close i),one_pow]
  | succ l ih =>
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (prime p).ne_zero).mp ?_
    rw [← norm_pow,Q.R.step,ih]

lemma shifted (S : Finset (Fin J)) (c : Fin J → ℤ) (i : ℕ) :
    Decay (bump^[i] (polySeries v p r (normQ v-1) u S c (diff Q.a Q.o)))
      (exp (log (normQ v)/2)^i) (exp (-(log (normQ v)/2))) := by
  have he : Decay (polySeries v p r (normQ v-1) u S c (diff Q.a Q.o)) 1
      (exp (-(log (normQ v)/2))) :=
    jet_decay h.config (fun b _ ↦ integral_coeff v (c b)) h.rad
  simpa only [one_mul,exp_neg,inv_inv] using he.shift (exp_pos _) i

lemma decay {ρ : ℝ} (hρ : 0 < ρ) (hb : ∀ i ∈ S, ‖Q.freq i‖ ≤ exp (-(loss v p + ρ)))
    (f : Fin J → ℤ[X]) (D : ℕ) :
    Decay (Q.series S f D) (exp ρ^D) (exp (-ρ)) := by
  have hc (c : Fin J → ℤ) :
      Decay (polySeries v p r (normQ v-1) u S c (diff Q.a Q.o)) 1 (exp (-ρ)) := by
    refine ⟨zero_le_one,(exp_pos _).le,exp_lt_one_iff.mpr (by linarith),fun n ↦ ?_⟩
    rw [one_mul]
    refine norm_sum_bound _ (by positivity) fun i hi ↦ ?_
    rw [norm_mul,norm_div,norm_pow,div_eq_mul_inv]
    refine (mul_le_of_le_one_left (by positivity) (integral_coeff v _)).trans ?_
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb i hi) n) (h.config.factorial_loss n)
      (by positivity) (by positivity)).trans_eq ?_
    rw [← exp_nat_mul,← Real.exp_add,← exp_nat_mul]
    congr 1
    ring
  refine ⟨by positivity,by positivity,exp_lt_one_iff.mpr (by linarith),fun k ↦ ?_⟩
  unfold series mixedSeries
  refine norm_sum_bound _ (by positivity) fun i hi ↦ ?_
  have h1 := ((hc (fun b ↦ (f b).coeff i)).shift (exp_pos _) i).bound k
  simp only [one_mul,exp_neg,inv_inv] at h1
  rw [exp_neg]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_exp_iff.mpr hρ.le) (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity))

lemma expansion (hf : ∀ i, (f i).natDegree ≤ D) (l n k : ℕ) :
    let z := pt (Kv v) (radix p) l n
    Interpolation.coeff (Q.series S f D) z k =
      ∑ e ∈ range (k+1), jet S (fun i ↦ poly f z e i * Q.R.X l i ^ n)
        (diff Q.a Q.o) (rescale (normQ v-1) (logs (s := s) v p r u)) (k-e) := by
  intro z
  have hz : ‖z‖ ≤ 1 := pt_norm h.config _ _
  unfold series mixedSeries
  rw [coeff_sum (D := fun i ↦ exp (log (normQ v)/2)^i)
    (ρ := exp (-(log (normQ v)/2))) (fun i _ ↦ Q.shifted h S _ i) hz]
  have hdec (c : Fin J → ℤ) :
      Decay (polySeries v p r (normQ v-1) u S c (diff Q.a Q.o)) 1
        (exp (-(log (normQ v)/2))) := by simpa using Q.shifted h S c 0
  simp only [shift_coeff (hdec _) (exp_pos _) hz]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  have hv (i) : expKv (z * frequency (diff Q.a Q.o i)
      (rescale (normQ v-1) (logs (s := s) v p r u))) = Q.R.X l i ^ n := Q.value h _ _ _
  unfold polySeries
  have hb : ∀ i, ‖rescale (normQ v-1) (fun k ↦ localLog v p r (localUnit v (u k))) i‖ ≤ rad v p := h.rad
  simp only [translate_jet h.config hb hz,jet,poly_formula hf,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun i _ ↦ ?_
  unfold logs at hv ⊢
  rw [hv]
  ring
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalSmall

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

open Interpolation
variable {S : Finset (Fin J)} {f : Fin J → ℤ[X]} {l n : ℕ}


def raw (S : Finset (Fin J)) (f : Fin J → ℤ[X]) (l n : ℕ) :=
  ∑ i ∈ S, poly f (pt (Kv v) (radix p) l n) 0 i * Q.R.X l i ^ n

def budget (s : ℕ) (v : FinitePlace K) (u : Fin (s-1) → K) (B δ : ℝ) :=
  unitMargin s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ

variable (h : UnitInput v s u t B δ p r)
include h

lemma zero_coeff (hf : ∀ i, (f i).natDegree ≤ D) (l n : ℕ) :
    Interpolation.coeff (Q.series S f D) (pt (Kv v) (radix p) l n) 0 =
      Q.raw S f l n := by
  rw [Q.expansion h hf]
  simp [raw,jet]

lemma small {y : Fin (s-1) → Kv v} (hj : ‖(t j:Kv v)‖ = 1)
    (hl : ∑ i, (t i:Kv v) * y i = 0)
    (herr : ∀ i, ‖logs (s := s) v p r u i - y i‖ ≤ ‖form v p r u t‖)
    (hbound : ∀ i, ‖y i‖ ≤ rad v p)
    (hf : ∀ i, (f i).natDegree ≤ D)
    (hm : Vanish Q.R S f (diff Q.a Q.o) t j l n m) (hk : k < m) :
    ‖Interpolation.coeff (Q.series S f D) (pt (Kv v) (radix p) l n) k‖ ≤
      exp (loss v p) * ‖form v p r u t‖ := by
  rw [Q.expansion h hf]
  refine norm_sum_bound _ (by positivity) fun e he ↦ ?_
  have := mem_range.mp he
  rw [jet_rescale,norm_div,norm_pow,h.denom,one_pow,div_one]
  refine jet_of_vanish h.config ?_ h.log_bound hbound (norm_nonneg _) herr
    ((hm e (by omega)).local_zero hl (norm_ne_zero_iff.mp (hj.trans_ne one_ne_zero)) _ (by omega))
  intro i _
  rw [norm_mul,norm_pow,Q.root_norm h,one_pow,mul_one]
  exact poly_norm hf (pt_norm h.config _ _) _ _

theorem upper {y : Fin (s-1) → Kv v} (hj : ‖(t j:Kv v)‖ = 1)
    (hl : ∑ i, (t i:Kv v) * y i = 0)
    (herr : ∀ i, ‖logs (s := s) v p r u i - y i‖ ≤ ‖form v p r u t‖)
    (hbound : ∀ i, ‖y i‖ ≤ rad v p)
    {ρ W : ℝ} (hρ : 0 < ρ) (hb : ∀ i ∈ S, ‖Q.freq i‖ ≤ exp (-(loss v p + ρ)))
    (hf : ∀ i, (f i).natDegree ≤ D)
    (hm : ∀ i < N, Vanish Q.R S f (diff Q.a Q.o) t j l (index p l i) m)
    (hc : W + D * ρ < (N*m:ℕ) * ρ)
    (ht : W + errorCost v p N m ≤ budget s v u B δ) (a n : ℕ) :
    ‖Q.raw S f a n‖ < exp (-W) := by
  have he := grid_schwarz (N := N) (m := m) h.config l (Q.decay h hρ hb f D)
    (mul_nonneg (exp_pos (loss v p)).le (norm_nonneg (form v p r u t)))
    (fun i hi _ hk ↦ Q.small h hj hl herr hbound hf (hm i hi) hk)
    (pt_norm h.config a n)
  rw [Q.zero_coeff h hf] at he
  refine he.trans_lt (max_lt ?_ ?_)
  · rw [← exp_nat_mul,← exp_nat_mul,← Real.exp_add, exp_lt_exp]
    linarith only [hc]
  · have hfac := pow_le_pow_left₀ (by positivity) (h.config.factorial_loss N) (2*m)
    refine (mul_le_mul_of_nonneg_left hfac (by positivity)).trans_lt ?_
    have hsmall : ‖form v p r u t‖ < exp (-(budget s v u B δ)) := h.sharp
    refine (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsmall (exp_pos _))
      (by positivity)).trans_le ?_
    rw [← exp_nat_mul,← Real.exp_add,← Real.exp_add,exp_le_exp]
    unfold errorCost at ht
    push_cast
    linarith only [ht]
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- RadicalChain

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Polynomial hiding map_pow map_prod map_sum map_mul map_ne_zero
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p n s : ℕ}
variable {u : Fin (s-1) → K} {b t : Fin (s-1) → ℤ} {z : K} {B δ : ℝ} {r : ℕ}
namespace Kummer.Frame
open Classical Feldman
variable {L : Fin (s-1) → ℕ} {F : ℝ} {J H D C N m k : ℕ} {j : Fin (s-1)}
    (Q : Frame s v u p r J L F)

open Interpolation
variable {S : Finset (Fin J)} {f : Fin J → ℤ[X]} {l n : ℕ}


structure Stage where
  level : ℕ
  nodes : ℕ
  mult : ℕ

def Next (x y : Stage) := y.level = x.level ∨ y.level = x.level+1

variable {x y : Stage} {b₀ : Fin J}

def moment (S : Finset (Fin J)) (f : Fin J → ℤ[X]) (t : Fin (s-1) → ℤ) (j : Fin (s-1))
    (l n e : ℕ) (w : Fin k → Fin (s-1)) :=
  Q.raw S (diffPoly f (diff Q.a Q.o) t j e w) l n

lemma fail (hxy : Next x y)
    (hy : ¬ Q.At b₀ f t j y.level y.nodes y.mult) :
    ∃ i < y.nodes, ∃ e k : ℕ, ∃ w : Fin k → Fin (s-1), e+k < y.mult ∧
      Q.moment (Q.R.keep Q.field x.level b₀) f t j y.level (index p y.level i) e w ≠ 0 := by
  by_contra! hn
  apply hy
  intro i hi
  have hv : Vanish Q.R (Q.R.keep Q.field x.level b₀) f (diff Q.a Q.o) t j
      y.level (index p y.level i) y.mult := by
    intro e he k hk w
    refine Eq.trans ?_ (hn i hi e k w (by omega))
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [poly_diff,zero_add,Nat.choose_zero_right,Nat.cast_one,one_mul]
    ring
  rcases hxy with hh|hh
  · rw [hh] at hv ⊢ <;> assumption
  rw [hh] at hv ⊢
  exact Vanish.split (prime p) Q.unity (index_coprime p x.level i) hv

lemma descend {a : ℕ} (hm : Vanish Q.R S f (diff Q.a Q.o) t j l n m) (ha : a ≤ m) :
    Vanish Q.R S f (diff Q.a Q.o) t j l n a :=
  fun e he i hi w ↦ hm e (by omega) i (by omega) w

lemma first {R : ℕ} (A : ℕ → Stage)
    (h0 : Q.At b₀ f t j (A 0).level (A 0).nodes (A 0).mult)
    (he : (A R).level = Q.last+1) (hf : f b₀ ≠ 0)
    (hd : (f b₀).natDegree < (A R).nodes*(A R).mult) :
    ∃ a < R, Q.At b₀ f t j (A a).level (A a).nodes (A a).mult ∧
      ¬ Q.At b₀ f t j (A (a+1)).level (A (a+1)).nodes (A (a+1)).mult := by
  by_contra! hn
  apply Q.finish (t := t) (j := j) hf hd
  rw [← he]
  clear he hd
  induction R with
  | zero => exact h0
  | succ R ih => exact hn R (by omega) (ih (fun a ha ↦ hn a (by omega)))

lemma bound (h : UnitInput v s u t B δ p r)
    {z : Fin (s-1) → Kv v} (hj : ‖(t j:Kv v)‖ = 1)
    (hl : ∑ i, (t i:Kv v) * z i = 0)
    (herr : ∀ i, ‖logs (s := s) v p r u i - z i‖ ≤ ‖form v p r u t‖)
    (hbound : ∀ i, ‖z i‖ ≤ rad v p)
    {ρ W : ℝ} (hρ : 0 < ρ) (hb : ∀ i, ‖Q.freq i‖ ≤ exp (-(loss v p + ρ)))
    (hf : ∀ i, (f i).natDegree ≤ D)
    (hx : Q.At b₀ f t j x.level x.nodes x.mult)
    (ha : m + y.mult ≤ x.mult)
    (hc : W + D * ρ < (x.nodes*m:ℕ) * ρ)
    (ht : W + errorCost v p x.nodes m ≤ budget s v u B δ)
    {e : ℕ} (hek : e+k < y.mult) (w : Fin k → Fin (s-1)) (i : ℕ) :
    ‖Q.moment (Q.R.keep Q.field x.level b₀) f t j y.level (index p y.level i) e w‖ <
      exp (-W) := by
  exact Q.upper h hj hl herr hbound hρ (fun i _ ↦ hb i) (diff_degree hf w)
    (fun a ha' ↦ Q.descend ((hx a ha').diff e w) (by omega)) hc ht _ _
end Kummer.Frame
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
