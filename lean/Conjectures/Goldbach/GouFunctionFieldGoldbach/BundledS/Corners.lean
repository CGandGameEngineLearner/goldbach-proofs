import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Tags

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Squeeze
section
/- Gauss -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B : Type}
open GammaProg.Joint
namespace Window
variable (W : Window p B)

def Small (x : W.Space) (c : ℝ) := ∀ i, ‖x i‖ ≤ c
def Tiny (x : W.Space) (c : ℝ) := ∀ n, ‖W.coeff n x‖ ≤ c

variable {W} {x y : W.Space} {c : ℝ}

lemma Small.add (hx : W.Small x c) (hy : W.Small y c) : W.Small (x+y) c :=
  fun i => (PadicComplex.isNonarchimedean p (x i) (y i)).trans (max_le (hx i) (hy i))

lemma Small.sub (hx : W.Small x c) (hy : W.Small y c) : W.Small (x-y) c := by
  rw [sub_eq_add_neg]
  exact hx.add (fun i => by change ‖-y i‖ ≤ c;rw [norm_neg];exact hy i)

lemma Small.unit {z : ℂ_[p]} (hx : W.Small x c) (hz : ‖z‖ = 1) :
    W.Small (z • x) c := by
  intro i
  change ‖z*x i‖ ≤ c
  rw [norm_mul,hz,one_mul]
  exact hx i

lemma Small.point (b : Option B) (i : ℕ) : W.Small (W.point b i) 1 := by
  rintro ⟨d,j⟩
  rw [basis_eq]
  split <;> simp

lemma Small.undo (h : W.Separated) (d : B) (a : Option B) (i : ℕ) :
    W.Small (W.undo d a i) 1 := by
  cases a with
  | none =>
    induction i with
    | zero =>
      rw [Window.undo]
      exact ((point _ _).sub (point _ _)).unit (by rw [norm_inv,W.unit,inv_one])
    | succ i ih =>
      rw [Window.undo]
      exact (point _ _).add (ih.unit (W.unit _))
  | some b =>
    by_cases he : b = d
    · subst b
      rw [undo_same]
      exact (point _ _).unit (by rw [norm_inv,W.unit,inv_one])
    have he' : ‖(W.z b-W.z d)⁻¹‖ = 1 := by rw [norm_inv,h b d he,inv_one]
    induction i with
    | zero =>
      rw [Window.undo,ite_eq_right he]
      exact ((point _ _).sub (point _ _)).unit he'
    | succ i ih =>
      rw [Window.undo,ite_eq_right he]
      exact ((point _ _).sub (ih.unit (W.unit _))).unit he'

lemma Small.pull (h : W.Separated) (d : B) (hx : W.Small (W.difOp (W.z d) x) c) :
    W.Small x c := by
  have e : W.resolve h d (W.difOp (W.z d) x) = x := by
    rw [← mul_apply_eq_comp,W.inverse_left,one_apply_eq_self]
  have hc := (norm_nonneg _).trans (hx (none,0))
  intro i
  rw [← e, apply_eq_tsum_matrixEntry]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hc fun k => ?_
  have hs : ‖matrixEntry (W.resolve h d) i k‖ ≤ 1 := by
    change ‖W.resolve h d (W.point k.1 k.2) i‖ ≤ 1
    rw [resolve_point]
    exact undo h d _ _ i
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (hx k)

lemma Tiny.move (d : B) (hx : W.Tiny x c) : W.Tiny (W.difOp (W.z d) x) c := by
  intro n
  rw [dif_apply,map_sub,map_smul,sub_eq_add_neg]
  refine (PadicComplex.isNonarchimedean p _ _).trans (max_le ?_ ?_)
  · rw [← ContinuousLinearMap.comp_apply]
    cases n with
    | zero =>
      rw [origin_shift,zero_apply,norm_zero]
      exact (norm_nonneg _).trans (hx 0)
    | succ n =>
      rw [raised]
      exact hx n
  · rw [norm_neg,norm_smul,W.unit,one_mul]
    exact hx n

lemma pole_shift (W : Window p B) (b : B) (i : ℕ) (x : W.Space) :
    (W.shift x) (some b,i) = W.z b * (x (some b,i) + x (some b,i+1)) := by
  let f := fun j => (WeightedC0.coordCLM (w:=W.w) (p:=p) (some b,j))
  suffices (f i).comp W.shift = W.z b • (f i + f (i+1)) by
    exact DFunLike.congr_fun this x
  apply by_atoms
  rintro ⟨a,j⟩
  change W.shift (W.point a j) (some b,i) =
    W.z b * (W.point a j (some b,i) + W.point a j (some b,i+1))
  rw [shift_point]
  rcases a with _|d
  · simp [step,basis_eq]
  by_cases he : b = d
  · subst d
    cases j <;> simp [step,basis_eq,mul_add]
  cases j <;> simp [step,basis_eq,he]

lemma pole_dif (W : Window p B) (b d : B) (i : ℕ) (x : W.Space) :
    W.difOp (W.z d) x (some b,i) =
      (W.z b - W.z d) * x (some b,i) + W.z b * x (some b,i+1) := by
  rw [dif_apply]
  change W.shift x (some b,i) - W.z d * x (some b,i) = _
  rw [pole_shift]
  ring

lemma Tiny.poly (hx : W.Tiny x c) (hb : ∀ b i, ‖x (some b,i)‖ ≤ c) : W.Small x c := by
  rintro ⟨_|b,i⟩
  · have hn := (norm_nonneg _).trans (hx i)
    have he : ‖(W.coeff i - WeightedC0.coordCLM (w:=W.w) (p:=p) (none,i)) x‖ ≤ c := by
      let f := W.coeff i - WeightedC0.coordCLM (w:=W.w) (p:=p) (none,i)
      have h := (WeightedC0.hasSum_single x).map f.toLinearMap.toAddMonoidHom f.continuous
      change ‖f x‖ ≤ c
      rw [← show (∑' k, f (WeightedC0.single k (x k))) = f x from h.tsum_eq]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hn fun k => ?_
      have he : WeightedC0.single (w:=W.w) k (x k) = x k • W.point k.1 k.2 := by
        apply WeightedC0.ext
        intro j
        simp [point,WeightedC0.single]
      rw [he,map_smul,norm_smul]
      change ‖x k‖ * ‖W.coeff i (W.point k.1 k.2) - W.point k.1 k.2 (none,i)‖ ≤ c
      rw [coeff_point,basis_eq]
      rcases k with ⟨_|b,j⟩
      · simpa [raw] using hn
      · simp only [reduceCtorEq,false_and,↓reduceIte,sub_zero]
        exact (mul_le_of_le_one_right (norm_nonneg _) (W.raw_le _ _)).trans (hb b j)
    change ‖W.coeff i x - x (none,i)‖ ≤ c at he
    have h := PadicComplex.isNonarchimedean p (W.coeff i x) (-(W.coeff i x - x (none,i)))
    rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg] at h
    exact h.trans (max_le (hx i) he)
  · exact hb b i

lemma Tiny.reduce [Fintype B] (hx : W.Tiny x c) (hs : W.Separated) (N : ℕ)
    (hi : ∀ b i, N ≤ i → ‖x (some b,i)‖ ≤ c) : W.Small x c := by
  induction N generalizing x with
  | zero => exact hx.poly fun b i => hi b i (Nat.zero_le _)
  | succ N ih =>
    suffices ∀ S : Finset B, ∀ y : W.Space, W.Tiny y c →
        (∀ b i, N < i ∨ N = i ∧ b ∉ S → ‖y (some b,i)‖ ≤ c) → W.Small y c from by
      let S := (Set.finite_univ (α:=B)).toFinset
      exact this S x hx fun b i h => hi b i (h.resolve_right (by simp [S]))
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y hy ht
      exact ih hy fun b i hi => ht b i (by simp;omega)
    | @insert d S hd k =>
      intro y hy ht
      apply Small.pull hs d
      apply k _ (hy.move d)
      intro b i he
      rw [pole_dif]
      refine (PadicComplex.isNonarchimedean p _ _).trans (max_le ?_ ?_)
      · by_cases hb : b = d
        · rw [hb,sub_self,zero_mul,norm_zero]
          exact (norm_nonneg _).trans (hy 0)
        rw [norm_mul,hs b d hb,one_mul]
        apply ht
        simpa [hb] using he
      · rw [norm_mul,W.unit,one_mul]
        exact ht b _ (.inl (by omega))

theorem gauss [Fintype B] (hs : W.Separated) (hx : W.Tiny x c) :
    W.Small x c := by
  intro j
  apply le_of_forall_pos_le_add
  intro ε he
  have hc : 0 < c+ε := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hx 0)) he
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (‖x‖/(c+ε)) W.large
  rw [div_lt_iff₀ hc,mul_comm] at hN
  have hx' : W.Tiny x (c+ε) := fun n => le_trans (hx n) (le_add_of_nonneg_right he.le)
  refine hx'.reduce hs N (fun b i hi => ?_) j
  apply le_of_mul_le_mul_right _ (pow_pos W.pos i)
  exact (x.term_le_norm (some b,i)).trans (hN.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ W.large.le hi) hc.le))

end Window
end GammaProg.Poles
end
end

/- Smooth -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Poles
variable {p Q M a i j n : ℕ} [Fact p.Prime] {B : Type}
open GammaProg.Joint
namespace Window
variable (W : Window p B)

variable {I J : Type} {w : I → PosReal} {v : J → PosReal}

lemma extract_bound (w : I → PosReal) (i : I) (k : (Option B × ℕ) × I) :
    ‖if k.2 = i then atom p W.w k.1 else 0‖ ≤ (w i).1⁻¹ * (cross W.w w k).1 := by
  rw [cross,PosReal.mul_val]
  split
  · rename_i h
    rw [h,atom,WeightedC0.norm_single,norm_one,one_mul,mul_left_comm,inv_mul_cancel₀
      (w i).2.ne',mul_one]
  · rw [norm_zero]
    exact mul_nonneg (inv_nonneg.mpr (w i).2.le) (mul_nonneg (W.w _).2.le (w _).2.le)

def extract (w : I → PosReal) (i : I) : Arrow p (cross W.w w) W.w :=
  WeightedC0.mkCLM _ _ (inv_nonneg.mpr (w i).2.le) (W.extract_bound w i)

lemma extract_atom (i : I) (k : (Option B × ℕ) × I) :
    W.extract w i (atom p (cross W.w w) k) = if k.2=i then atom p W.w k.1 else 0 := by
  rw [extract,atom,WeightedC0.mkCLM_single,one_smul]

lemma extract_at (i : I) (k : Option B × ℕ) (x : Sp p (cross W.w w)) :
    W.extract w i x k = x (k,i) := by
  suffices (WeightedC0.coordCLM k).comp (W.extract w i) = WeightedC0.coordCLM (k,i) from
    DFunLike.congr_fun this x
  apply by_atoms
  rintro ⟨l,j⟩
  rw [ContinuousLinearMap.comp_apply,extract_atom]
  by_cases h : j = i <;> simp [h,atom,WeightedC0.single,eq_comm]
  grind

lemma extract_read (i : I) (n : ℕ) (x : Sp p (cross W.w w)) :
    W.coeff n (W.extract w i x) = W.read w n x i := by
  suffices (W.coeff n).comp (W.extract w i) = (WeightedC0.coordCLM i).comp (W.read w n) from
    DFunLike.congr_fun this x
  apply by_atoms
  rintro ⟨⟨a,l⟩,j⟩
  rw [ContinuousLinearMap.comp_apply,extract_atom,ContinuousLinearMap.comp_apply,read_atom]
  change W.coeff n (if j=i then W.point a l else 0) = _
  by_cases h : j = i <;> simp [h,coeff_point,atom,WeightedC0.single,eq_comm]

variable {W} {x : Sp p (cross W.w w)} {c : ℝ}

lemma gauss_joint [Fintype B] (hs : W.Separated)
    (hx : ∀ n, ‖W.read w n x‖ ≤ c) (k : (Option B × ℕ) × I) :
    ‖x k‖ * (w k.2).1 ≤ c := by
  rw [← le_div_iff₀ (w k.2).2]
  rw [← W.extract_at k.2 k.1 x]
  refine gauss hs ?_ k.1
  intro n
  rw [extract_read,le_div_iff₀ (w k.2).2]
  exact ((W.read w n x).term_le_norm _).trans (hx n)

lemma rate (W : Window p B) (hq : W.Size Q) (k l : Option B × ℕ) :
    ‖matrixEntry (W.U Q) k l‖ ^ 2 * ((W.w k).1) ^ 2 ≤ (W.w l).1 := by
  change ‖W.U Q (W.point l.1 l.2) k‖ ^ 2 * (W.r ^ k.2) ^ 2 ≤ W.r ^ l.2
  rw [U_point,Prod.mk.eta,← pow_mul,mul_comm k.2]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg W.pos.le _)) (W.speed hq l k)
  rw [sq]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rcases l with ⟨_|b,i⟩
  · simp only [image]
    split
    · exact Small.point _ _ _
    simp
  rcases k with ⟨d,j⟩
  rw [entry]
  split
  · exact short _ _ _ _ _
  simp

theorem smooth [Fintype B] (hs : W.Separated) (hq : W.Size Q)
    (hx : ∀ n, ‖W.read w n x‖ ≤ c) {T : Arrow p w v} (hT : ‖T‖ ≤ 1) :
    ‖kron (W.U Q) T x‖ ≤ Real.sqrt (c*‖x‖) := by
  have hc := (norm_nonneg _).trans (hx 0)
  apply (WeightedC0.norm_le_iff (Real.sqrt_nonneg _)).mpr
  intro i
  rw [apply_eq_tsum_matrixEntry,← le_div_iff₀ (cross W.w v i).2]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (Real.sqrt_nonneg _) (cross W.w v i).2.le) fun j => ?_
  have hT' : ‖matrixEntry T i.2 j.2‖ * (v i.2).1 ≤ (w j.2).1 := by
    have h := (weighted_matrixEntry_le_norm T i.2 j.2).trans hT
    rw [← mul_div_assoc,div_le_one (w _).2] at h
    exact h
  rw [le_div_iff₀ (cross W.w v i).2,Real.le_sqrt
    (mul_nonneg (norm_nonneg _) (cross W.w v i).2.le) (mul_nonneg hc (norm_nonneg _)),
    Joint.entry,norm_mul,norm_mul,cross,PosReal.mul_val]
  calc
    _ = (‖matrixEntry (W.U Q) i.1 j.1‖ ^ 2 * (W.w i.1).1 ^ 2) *
        (‖matrixEntry T i.2 j.2‖ * (v i.2).1)^2 * ‖x j‖^2 := by ring
    _ ≤ (W.w j.1).1 * (w j.2).1^2 * ‖x j‖^2 := by
      have h := W.rate hq i.1 j.1
      have hw := (W.w j.1).2
      have hv := (v i.2).2
      gcongr
    _ = (‖x j‖ * (w j.2).1) * (‖x j‖ * (cross W.w w j).1) := by
      rw [cross,PosReal.mul_val]
      ring
    _ ≤ _ := mul_le_mul (gauss_joint hs hx j) (x.term_le_norm j)
      (mul_nonneg (norm_nonneg _) (cross W.w w j).2.le) hc

lemma read_shift (hx : ∀ n, ‖W.read w n x‖ ≤ c) (a n : ℕ) :
    ‖W.read w n (kron (W.shift^a) (1:Joint.Endo p w) x)‖ ≤ c := by
  induction a generalizing n with
  | zero =>
    rw [pow_zero,Joint.one,one_apply_eq_self]
    exact hx n
  | succ a ih =>
    have he := Joint.mul W.shift (W.shift^a) (1:Joint.Endo p w) 1
    rw [one_mul,← pow_succ'] at he
    rw [← he,mul_apply_eq_comp,← ContinuousLinearMap.comp_apply]
    cases n with
    | zero =>
      rw [start,zero_apply,norm_zero]
      exact (norm_nonneg _).trans (hx 0)
    | succ n =>
      rw [next,ContinuousLinearMap.comp_apply,one_apply_eq_self]
      exact ih n

lemma smooth_twist [Fintype B] (hs : W.Separated) (hq : W.Size Q)
    (hx : ∀ n, ‖W.read w n x‖ ≤ c) {T : Joint.Endo p w} (hT : ‖T‖ ≤ 1)
    (ha : W.r^a ≤ 2) :
    ‖kron (W.twist Q a) T x‖ ≤ Real.sqrt (c*(2*‖x‖)) := by
  have he := Joint.mul (W.U Q) (W.shift^a) T 1
  rw [mul_one] at he
  rw [twist,← he,mul_apply_eq_comp]
  refine (smooth hs hq (read_shift hx a) hT).trans (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hx 0))))
  apply ContinuousLinearMap.le_of_opNorm_le
  refine (Roll.wnorm W w _).trans (le_trans ?_ ha)
  clear he ha
  induction a with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ a ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih W.shift_bound (norm_nonneg _)
      (pow_nonneg W.pos.le _))

theorem smooth_global [Fintype B] {A : Type} [Fintype A] (F : Family p w A)
    (hs : W.Separated) (hq : W.Size Q)
    (hF : ∀ a, ‖F.op a‖ ≤ 1) (ha : ∀ a, W.r^F.ex a ≤ 2)
    (hx : ∀ n, ‖W.read w n x‖ ≤ c) :
    ‖F.global W Q x‖ ≤ Real.sqrt (c*(2*‖x‖)) := by
  rw [Family.global,sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.sqrt_nonneg _)
    fun a _ => smooth_twist hs hq hx (hF a) (ha a)

end Window
end GammaProg.Poles
end
end

/- Induction -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Splice
variable {p : ℕ} [Fact p.Prime] {I J K L D R : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : R → PosReal}
open GammaProg.Joint GammaProg.Poles GammaProg.Poles.Window

structure Split (E A : Arrow p w v) (k : Arrow p v w) : Prop where
  base : ‖E‖ ≤ 1
  step : ‖A‖ ≤ 1
  back : ‖k‖ ≤ 1
  fix : ∀ x, E (k (E x)) = E x
  lift : ∀ x, E x = 0 → ∃ y, E y = A x ∧ A y = 0

structure Test (E A : Arrow p w v) (x : ℕ → Sp p v) where
  L : ℕ → Endo p v
  M : ℕ → Endo p w
  b : ℕ → Sp p w
  base : ∀ n y, L n (E y) = E (M n y)
  step : ∀ n y, L (n+1) (A y) = A (M n y)
  start : L 0 (x 0) = E (b 0)
  next : ∀ n, L (n+1) (x (n+1)) = E (b (n+1)) - A (b n)

variable {E A : Arrow p w v} {k : Arrow p v w} {x : ℕ → Sp p v}

def Soluble (E A : Arrow p w v) (x : ℕ → Sp p v) :=
  ∀ n y, (∀ t : Test E A x, ∃ u, E u = t.L n y) → ∃ u, E u = y

def normal (A : Arrow p w v) (k : Arrow p v w) (x : ℕ → Sp p v) : ℕ → Sp p v
  | 0 => x 0
  | n+1 => x (n+1) + A (k (normal A k x n))

def Holds (E A : Arrow p w v) (x : ℕ → Sp p v) (n : ℕ) (y : Sp p v) :=
  ∀ t : Test E A x, ∃ c, E c = t.L n y ∧ A c = A (t.b n)

lemma Holds.hit (hs : Split E A k) (hx : Soluble E A x)
    {n : ℕ} {y : Sp p v} (h : Holds E A x n y) : E (k y) = y := by
  obtain ⟨u,rfl⟩ := hx n y fun t => by
    obtain ⟨c,hc,_⟩ := h t
    exact ⟨c,hc⟩
  exact hs.fix u

lemma Split.normal_holds (hs : Split E A k) (hx : Soluble E A x) (n : ℕ) :
    Holds E A x n (normal A k x n) := by
  induction n with
  | zero =>
    intro t
    exact ⟨t.b 0,t.start.symm,rfl⟩
  | succ n ih =>
    intro t
    obtain ⟨c,hc,ha⟩ := ih t
    have he : E (t.M n (k (normal A k x n)) - c) = 0 := by
      rw [map_sub,← t.base,ih.hit hs hx,hc,sub_self]
    obtain ⟨u,hu,hv⟩ := hs.lift _ he
    refine ⟨t.b (n+1)+u,?_,by rw [map_add,hv,add_zero]⟩
    rw [map_add,hu,map_sub,ha,normal,map_add,t.next,t.step]
    abel

lemma Split.normal_fix (hs : Split E A k) (hx : Soluble E A x) (n : ℕ) :
    E (k (normal A k x n)) = normal A k x n := (hs.normal_holds hx n).hit hs hx

lemma stiff {T : Arrow p w v} (ht : ‖T‖ ≤ 1) (y : Sp p w) : ‖T y‖ ≤ ‖y‖ := by
  simpa only [one_mul] using T.le_of_opNorm_le ht y

lemma Split.closeness (hs : Split E A k) {z : ℕ → Sp p v} {c : ℝ}
    (h : ∀ n, ‖x n - z n‖ ≤ c) (n : ℕ) :
    ‖normal A k x n - normal A k z n‖ ≤ c := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rw [normal,normal,add_sub_add_comm,← map_sub,← map_sub]
    exact (WeightedC0.norm_add_le_max _ _).trans (max_le (h _)
      ((stiff hs.step _).trans ((stiff hs.back _).trans ih)))

variable {B : Type} (W : Window p B)

def up (H : Arrow p w v) : Arrow p (cross W.w w) (cross W.w v) := kron (1:W.Endo) H
def lin (H : Arrow p w v) : Arrow p (cross W.w w) (cross W.w v) := kron W.shift H
def vary (E A : Arrow p w v) : Arrow p (cross W.w w) (cross W.w v) := up W E - lin W A
def gauge (H : Joint.Endo p w) : Joint.Endo p (cross W.w w) := 1 - lin W H
def readout (y : Sp p (cross W.w w)) (n : ℕ) := W.read w n y

variable {W}

lemma up_comp (E : Arrow p w v) (A : Arrow p u w) (x : Sp p (cross W.w u)) :
    up W E (up W A x) = up W (E.comp A) x := by
  rw [up,up,← ContinuousLinearMap.comp_apply,Joint.comp,up]
  rfl

lemma lin_comp (E : Arrow p w v) (A : Arrow p u w) (x : Sp p (cross W.w u)) :
    lin W E (up W A x) = lin W (E.comp A) x := by
  rw [lin,up,← ContinuousLinearMap.comp_apply,Joint.comp,lin]
  rfl

lemma comp_lin (E : Arrow p w v) (A : Arrow p u w) (x : Sp p (cross W.w u)) :
    up W E (lin W A x) = lin W (E.comp A) x := by
  rw [up,lin,← ContinuousLinearMap.comp_apply,Joint.comp,lin]
  rfl

lemma up_norm (E : Arrow p w v) : ‖up W E‖ ≤ ‖E‖ :=
  (Joint.bound _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le)

lemma read_up (E : Arrow p w v) (y : Sp p (cross W.w w)) (n : ℕ) :
    readout W (up W E y) n = E (readout W y n) := DFunLike.congr_fun (W.same n E) y

lemma normal_gauge (A : Arrow p w v) (k : Arrow p v w) (y : Sp p (cross W.w v)) (n : ℕ) :
    normal A k (readout W (gauge W (A.comp k) y)) n = readout W y n := by
  have he (j) : readout W (gauge W (A.comp k) y) j =
      readout W y j - readout W (lin W (A.comp k) y) j := by
    rw [gauge,sub_apply,one_apply_eq_self,readout,map_sub]; rfl
  induction n with
  | zero =>
    have h : readout W (lin W (A.comp k) y) 0 = 0 := DFunLike.congr_fun (W.start (A.comp k)) y
    rw [normal,he,h,sub_zero]
  | succ n ih =>
    have h : readout W (lin W (A.comp k) y) (n+1) = A (k (readout W y n)) :=
      DFunLike.congr_fun (W.next n (A.comp k)) y
    rw [normal,he,h,ih,sub_add_cancel]

lemma Split.residual (hs : Split E A k) {z y : Sp p (cross W.w v)}
    (hx : Soluble E A (readout W z)) (n : ℕ) :
    ‖readout W (z - vary W E A (up W k y)) n‖ ≤ ‖z - gauge W (A.comp k) y‖ := by
  let b := gauge W (A.comp k) y
  have h (i) : ‖readout W z i - readout W b i‖ ≤ ‖z - b‖ := by
    rw [readout,readout,← map_sub]
    apply read_small
  have h' := hs.closeness h n
  dsimp only [b] at h'
  rw [normal_gauge] at h'
  have he : z - vary W E A (up W k y) =
      z - b + (y - up W E (up W k y)) := by
    rw [vary,sub_apply,lin_comp]
    dsimp only [b,gauge]
    rw [sub_apply,one_apply_eq_self]
    abel
  rw [he]
  have ee : ‖readout W y n - E (k (readout W y n))‖ ≤ ‖z - b‖ := by
    let d := normal A k (readout W z) n - readout W y n
    have hd : readout W y n - E (k (readout W y n)) = E (k d) + -d := by
      dsimp only [d]
      rw [map_sub,map_sub,hs.normal_fix hx]
      abel
    rw [hd]
    apply (WeightedC0.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le ((stiff hs.base _).trans ((stiff hs.back _).trans h')) h'
  change ‖W.read v n _‖ ≤ _
  rw [map_add,map_sub,map_sub]
  apply (WeightedC0.norm_add_le_max _ _).trans
  refine max_le (h n) ?_
  change ‖readout W y n - readout W (up W E (up W k y)) n‖ ≤ _
  rw [read_up,read_up]
  exact ee
end Splice
end GammaProg
end
end

/- Contract -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Splice
variable {p : ℕ} [Fact p.Prime] {I J K L D R : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : R → PosReal}
open GammaProg.Joint GammaProg.Poles GammaProg.Poles.Window

structure Contract (D C : Arrow p u w) (E A : Arrow p w v)
    (h : Arrow p w u) (k : Arrow p v w) : Prop where
  nD : ‖D‖ ≤ 1
  nC : ‖C‖ ≤ 1
  nE : ‖E‖ ≤ 1
  nA : ‖A‖ ≤ 1
  nh : ‖h‖ ≤ 1
  nk : ‖k‖ ≤ 1
  hom : ∀ y, D (h y) + k (E y) = y
  sq : ∀ z, E (D z) = 0
  mix : ∀ z, E (C z) + A (D z) = 0
  quad : ∀ z, A (C z) = 0

variable {D₀ C : Arrow p u w} {E A : Arrow p w v} {h : Arrow p w u}
    {k : Arrow p v w} {B : Type} {W : Window p B}

lemma Contract.split (s : Contract D₀ C E A h k) : Split E A k := by
  refine ⟨s.nE,s.nA,s.nk,fun x => ?_,fun x hx => ?_⟩
  · have he := congrArg E (s.hom x)
    rwa [map_add,s.sq,zero_add] at he
  · have he := s.hom x
    rw [hx,map_zero,add_zero] at he
    have hg := s.mix (h x)
    rw [he] at hg
    exact ⟨-C (h x),by rw [map_neg,eq_neg_of_add_eq_zero_left hg,neg_neg],by rw [map_neg,s.quad,neg_zero]⟩

lemma up_pair (X : Arrow p w v) (f : W.Space) (y : Sp p w) :
    up W X (pair f y) = pair f (X y) := by rw [up,act,one_apply_eq_self]

lemma lin_pair (X : Arrow p w v) (f : W.Space) (y : Sp p w) :
    lin W X (pair f y) = pair (W.shift f) (X y) := by rw [lin,act]

lemma gauge_pair (X : Joint.Endo p w) (f : W.Space) (y : Sp p w) :
    gauge W X (pair f y) = pair f y - pair (W.shift f) (X y) := by
  rw [gauge,sub_apply,one_apply_eq_self,lin_pair]

lemma Contract.conjugate (s : Contract D₀ C E A h k) (y : Sp p (cross W.w w)) :
    vary W E A (gauge W (C.comp h) y) = gauge W (A.comp k) (up W E y) := by
  suffices (vary W E A).comp (gauge W (C.comp h)) =
      (gauge W (A.comp k)).comp (up W E) from DFunLike.congr_fun this y
  apply by_pairs
  intro f x
  have he : E (C (h x)) = A (k (E x)) - A x := by
    have hm := s.mix (h x)
    have ht := congrArg A (s.hom x)
    rw [map_add] at ht
    rw [← ht]
    exact eq_sub_iff_add_eq.mpr (by rw [← add_assoc,hm,zero_add])
  rw [ContinuousLinearMap.comp_apply,gauge_pair,vary,sub_apply,
    map_sub,map_sub,up_pair,up_pair,lin_pair,lin_pair,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    up_pair,gauge_pair,ContinuousLinearMap.comp_apply,s.quad,he,
    ← right_apply (W.shift f) (A (k (E x)) - A x),map_sub,← right_apply (W.shift (W.shift f)) (0:Sp p v),map_zero]
  simp only [right_apply]
  abel

lemma Contract.difference (s : Contract D₀ C E A h k) (y : Sp p (cross W.w w)) :
    gauge W (C.comp h) y - vary W D₀ C (up W h y) = up W k (up W E y) := by
  have hl : up W D₀ (up W h y) + up W k (up W E y) = y := by
    suffices (up W D₀).comp (up W h) + (up W k).comp (up W E) = 1 from DFunLike.congr_fun this y
    apply by_pairs
    intro f x
    rw [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      up_pair,up_pair,up_pair,up_pair,one_apply_eq_self,
      ← right_apply,← right_apply f (k (E x)),← map_add,s.hom,right_apply]
  rw [gauge,vary,sub_apply,sub_apply,one_apply_eq_self,lin_comp]
  exact (sub_sub_sub_cancel_right _ _ _).trans (sub_eq_of_eq_add' hl.symm)

structure Gate (W : Window p B) (H P : Joint.Endo p w) : Prop where
  small : ‖P‖ ≤ 1
  proj : P.comp P = P
  keep : P.comp (H.comp P) = H.comp P
  inv : BoundedInv (gauge W (H.comp P)) 2

variable {P U : Joint.Endo p w} {R₀ : Joint.Endo p v}

lemma Gate.project (g : Gate W U P) (x : Sp p (cross W.w w)) : up W P (up W P x) = up W P x :=
  by rw [up_comp,g.proj]

lemma Gate.exact (_g : Gate W U P) {x : Sp p (cross W.w w)} (hx : up W P x = x) :
    gauge W (U.comp P) x = gauge W U x := by
  rw [gauge,gauge,sub_apply,sub_apply,← lin_comp,hx]

lemma Gate.lower (g : Gate W U P) {x : Sp p (cross W.w w)} (hx : up W P x = x) :
    ‖x‖ ≤ 2 * ‖gauge W U x‖ := by
  obtain ⟨V,hv,hl,_⟩ := g.inv
  rw [← g.exact hx]
  have h := V.le_of_opNorm_le hv (gauge W (U.comp P) x)
  rwa [← mul_apply_eq_comp,hl,one_apply_eq_self] at h

lemma Gate.solve (g : Gate W U P) (x : Sp p (cross W.w w)) :
    ∃ y, up W P y = y ∧ gauge W U y = up W P x ∧ ‖y‖ ≤ 2 * ‖x‖ := by
  obtain ⟨V,hv,_,hr⟩ := g.inv
  let y := V (up W P x)
  have he : gauge W (U.comp P) y = up W P x := by
    rw [show y = V _ from rfl,← mul_apply_eq_comp,hr,one_apply_eq_self]
  have hs : up W P y = y := by
    have h := congrArg (up W P) he
    rw [g.project,gauge,sub_apply,one_apply_eq_self,map_sub,comp_lin,g.keep] at h
    rw [gauge,sub_apply,one_apply_eq_self] at he
    exact sub_left_injective (h.trans he.symm)
  refine ⟨y,hs,(g.exact hs).symm.trans he,?_⟩
  exact (V.le_of_opNorm_le hv _).trans
    (mul_le_mul_of_nonneg_left (stiff ((up_norm _).trans g.small) _) (by norm_num))

lemma stiff_up {H : Arrow p w v} (b : ‖H‖ ≤ 1) (x : Sp p (cross W.w w)) :
    ‖up W H x‖ ≤ ‖x‖ := stiff ((up_norm _).trans b) _

lemma nonarch (x y : Sp p w) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (WeightedC0.norm_add_le_max _ _).trans_eq (by rw [norm_neg])

lemma vary_bound (hE : ‖E‖ ≤ 1) (hA : ‖A‖ ≤ 1) (x : Sp p (cross W.w w)) :
    ‖vary W E A x‖ ≤ W.r * ‖x‖ := by
  rw [vary,sub_apply]
  refine (nonarch _ _).trans (max_le ((stiff_up hE _).trans
    (le_mul_of_one_le_left (norm_nonneg _) W.large.le)) ?_)
  apply ContinuousLinearMap.le_of_opNorm_le
  exact (Joint.bound _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans W.shift_bound)

lemma preserve {H : Arrow p w v} (h : R₀.comp (H.comp P) = H.comp P) {x : Sp p (cross W.w w)}
    (hx : up W P x = x) : up W R₀ (up W H x) = up W H x := by
  rw [← hx,up_comp H P,up_comp,h]

theorem Contract.vertical (s : Contract D₀ C E A h k) (g : Gate W (C.comp h) P)
    (j : Gate W (A.comp k) R₀) (he : R₀.comp (E.comp P) = E.comp P)
    {x : Sp p (cross W.w w)} (hx : vary W E A x = 0) :
    ∃ z, ‖x - vary W D₀ C z‖ ≤ 2*W.r*‖x - up W P x‖ := by
  obtain ⟨y,hy,hg,_⟩ := g.solve x
  have hb := j.lower (preserve he hy)
  rw [← s.conjugate,hg] at hb
  have hz := vary_bound s.nE s.nA (x - up W P x)
  rw [map_sub,hx,zero_sub,norm_neg] at hz
  refine ⟨up W h y,?_⟩
  have eh := s.difference y
  rw [hg] at eh
  have eq : x - vary W D₀ C (up W h y) = x - up W P x + up W k (up W E y) := by
    rw [← eh,sub_add_sub_cancel]
  rw [eq,mul_assoc]
  refine (WeightedC0.norm_add_le_max _ _).trans (max_le ?_
    ((stiff_up s.nk _).trans (hb.trans (mul_le_mul_of_nonneg_left hz (by norm_num)))))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [W.large])

theorem Split.horizontal {Q : ℕ} (s : Split E A k) (g : Gate W (A.comp k) R₀)
    [Fintype B] (hs : W.Separated) (hq : W.Size Q) {L : Type} [Fintype L] (F : Family p v L)
    (hF : ∀ a, ‖F.op a‖ ≤ 1) (ha : ∀ a, W.r^F.ex a ≤ 2)
    {x : Sp p (cross W.w v)} (hx : Soluble E A (readout W x)) :
    ∃ z, ‖F.global W Q (x - vary W E A z)‖ ≤
        Real.sqrt (‖x - up W R₀ x‖ * (4 * W.r * ‖x‖)) := by
  obtain ⟨y,_,hg,hy⟩ := g.solve x
  refine ⟨up W k y,?_⟩
  have hh := s.residual (y:=y) hx
  rw [hg] at hh
  refine (smooth_global F hs hq hF ha hh).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  rw [show 4 * W.r * ‖x‖ = 2*(W.r * (2*‖x‖)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (nonarch _ _).trans (max_le ?_ ((vary_bound s.base s.step _).trans
    (mul_le_mul_of_nonneg_left ((stiff_up s.back _).trans hy) W.pos.le)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [W.large])

end GammaProg.Splice
end
end

/- Squeeze -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Splice
variable {p : ℕ} [Fact p.Prime] {I J K L D R : Type}
    {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
    {t : L → PosReal} {g : D → PosReal} {e : R → PosReal}
open GammaProg.Joint GammaProg.Poles GammaProg.Poles.Window

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ_[p] X]
    [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y]
    {T : X →L[ℂ_[p]] X} {V : Y →L[ℂ_[p]] Y} {δ : ℝ} {z : ℂ_[p]}
    {Z : Submodule ℂ_[p] X} {D : Y →ₗ[ℂ_[p]] X}

lemma geom_bound (hd : ∀ y, D (V y) = T (D y)) {x : X}
    (h : ∃ y, D y = x - z • T x) (m : ℕ) :
    ∃ y, D y = x - z^m • (T^m) x := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+z • V b,?_⟩
    rw [map_add,map_smul,hd,hb,map_sub,map_smul,smul_sub,smul_smul,
      ha,pow_succ',pow_succ' T,mul_apply_eq_comp,sub_add_sub_cancel]

theorem into_closure (hd : ∀ y, D (V y) = T (D y)) (hi : ∀ y, D y ∈ Z)
    {m : ℕ} (hn : 0 ≤ δ) (hs : ‖z^m‖ * δ < 1)
    (h : ∀ x ∈ Z, ∃ y, ‖(T^m) x - D y‖ ≤ δ * ‖x‖) {x : X} (hx : x ∈ Z)
    (he : ∃ y, D y = x - z • T x) :
    x ∈ closure (D.range : Set X) := by
  let c := ‖z^m‖ * δ
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg _) hn
  obtain ⟨a,ha⟩ := geom_bound hd he m
  have hh (r : ℕ) : ∃ y, ‖x - D y‖ ≤ c^r * ‖x‖ := by
    induction r with
    | zero => exact ⟨0,by simp⟩
    | succ r ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨w,hw⟩ := h (x-D y) (Z.sub_mem hx (hi y))
      have hp : D ((V^m) y) = (T^m) (D y) := by
        suffices ∀ j : ℕ, D ((V^j) y) = (T^j) (D y) from this m
        intro j
        induction j with
        | zero => simp
        | succ m ih =>
          rw [pow_succ',pow_succ' T,mul_apply_eq_comp,mul_apply_eq_comp,hd,ih]
      refine ⟨a + z^m • ((V^m) y + w),?_⟩
      rw [map_add,map_smul,map_add,hp,ha,← sub_sub,
        sub_sub_cancel,← smul_sub,← sub_sub,← map_sub,norm_smul,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
        (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_left hy hc)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hs).mul_const ‖x‖
  rw [zero_mul] at ht
  obtain ⟨n,hne⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,hy⟩ := hh n
  exact ⟨D y,⟨y,rfl⟩,by rw [dist_eq_norm]; exact hy.trans_lt hne⟩

theorem exact_tiny (ht : Resolved T z) (hv : Resolved V z)
    (hd : ∀ y, D (V y) = T (D y)) (hi : ∀ y, D y ∈ Z)
    (hc : ∀ x ∈ Z, T x ∈ Z) {m : ℕ} (hn : 0 ≤ δ) (hs : ‖z^m‖ * δ < 1)
    (h : ∀ x ∈ Z, ∃ y, ‖(T^m) x - D y‖ ≤ δ * ‖x‖)
    {x : X} (hx : x ∈ Z) (hr : Root T z x) :
    ∃ y, Root V z y ∧ D y = x := by
  obtain ⟨n,hN⟩ := hr
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hN
    subst x
    exact ⟨0,(roots V z).zero_mem,map_zero _⟩
  | succ n ih =>
    have hh : Root T z x := ⟨_,hN⟩
    rw [pow_succ,mul_apply_eq_comp] at hN
    have hy : (1-z • T) x ∈ Z := Z.sub_mem hx (Z.smul_mem z (hc x hx))
    obtain ⟨y,_,he⟩ := ih hy hN
    exact boundary_closed_at_root hv ht hd hh (into_closure hd hi hn hs h hx ⟨y,he⟩)

end
end Splice
end GammaProg
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Origin
section
/- Stairs -/
section
noncomputable section
open Finset GammaDwork GpFruit GpFruit.Rank GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Stairs
variable {p : ℕ} [Fact p.Prime] {I J K L : Type} {g : I → ℕ} {v : J → ℕ} {u : K → ℕ}
open Tate
abbrev Map (p : ℕ) [Fact p.Prime] (I J : Type) := Lattice p I →ₗ[padicValSubring p] Lattice p J

def Low (g : I → ℕ) (n : ℕ) (x : Lattice p I) := ∀ i, n ≤ g i → x i = 0
def Filtered (g : I → ℕ) (v : J → ℕ) (A : Map p I J) :=
  ∀ n x, Low g n x → Low v n (A x)
def Tight (g : I → ℕ) (A : Map p I I) := ∀ n x, Low g (n+1) x → Low g n (x - A x)

variable {n : ℕ} {x y : Lattice p I}

lemma low_null (hx : Low g 0 x) : x = 0 := by
  apply Finsupp.ext
  intro i
  exact hx i (Nat.zero_le _)

lemma low_zero (n : ℕ) : Low g n (0:Lattice p I) := fun _ _ => rfl

lemma Low.add (hx : Low g n x) (hy : Low g n y) : Low g n (x + y) := by
  intro i hi
  rw [Finsupp.add_apply,hx i hi,hy i hi,zero_add]

lemma Low.sub (hx : Low g n x) (hy : Low g n y) : Low g n (x - y) := by
  intro i hi
  rw [Finsupp.sub_apply,hx i hi,hy i hi,sub_zero]

lemma Low.succ (hx : Low g n x) : Low g (n+1) x := fun i hi => hx i (by omega)

lemma bound (g : I → ℕ) (x : Lattice p I) : ∃ n, Low g n x := by
  refine ⟨x.support.sup g+1,fun i hi => ?_⟩
  by_contra h
  exact (not_le.mpr hi) (le_sup (f:=g) (Finsupp.mem_support_iff.mpr h))

lemma atom (i : I) : Low g (g i+1) (Finsupp.single i (1:padicValSubring p)) := by
  intro j hj
  rw [Finsupp.single_eq_of_ne (show j ≠ i by rintro rfl;omega)]

lemma Filtered.lower {A : Map p I J} (h : Filtered g v A) : Lower g v A :=
  fun i j hj => h _ _ (atom i) j hj

lemma restrict {A : Map p I J} (h : Lower g v A) : Filtered g v A := by
  intro n x hx j hj
  have he : x = ∑ i ∈ x.support, x i • Finsupp.single i (1:padicValSubring p) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single x).symm
  rw [he,map_sum,Finsupp.finsetSum_apply]
  refine sum_eq_zero fun i hi => ?_
  have hn := Finsupp.mem_support_iff.mp hi
  have hl : g i < v j := lt_of_lt_of_le (lt_of_not_ge fun e => hn (hx i e)) hj
  rw [map_smul,Finsupp.smul_apply,h i j hl,smul_zero]

variable {A : Map p I I}

lemma Tight.onto (h : Tight g A) {W : Submodule (padicValSubring p) (Lattice p I)}
    (hw : ∀ x ∈ W, A x ∈ W) (hx : x ∈ W) (hl : Low g n x) :
    ∃ y, y ∈ W ∧ Low g n y ∧ A y = x := by
  induction n generalizing x with
  | zero =>
    rw [low_null hl]
    exact ⟨0,W.zero_mem,low_zero _,map_zero _⟩
  | succ n ih =>
    obtain ⟨y,hy,hb,he⟩ := ih (W.sub_mem hx (hw x hx)) (h n x hl)
    exact ⟨x+y,W.add_mem hx hy,hl.add hb.succ,by rw [map_add,he,add_sub_cancel]⟩

lemma Tight.null (h : Tight g A) (hx : A x = 0) : x = 0 := by
  obtain ⟨n,hn⟩ := bound g x
  induction n with
  | zero => exact low_null hn
  | succ n ih =>
    have hl := h n x hn
    rw [hx,sub_zero] at hl
    exact ih hl

lemma Tight.bij (h : Tight g A) : Function.Bijective A := by
  constructor
  · intro x y e
    exact sub_eq_zero.mp (h.null (x:=x-y) (by rw [map_sub,e,sub_self]))
  · intro x
    obtain ⟨n,hn⟩ := bound g x
    obtain ⟨y,_,_,hy⟩ := h.onto (W:=⊤) (by simp) (by trivial) hn
    exact ⟨y,hy⟩

def Tight.back (h : Tight g A) : Map p I I := (LinearEquiv.ofBijective A h.bij).symm.toLinearMap

lemma Tight.right (h : Tight g A) (x : Lattice p I) : A (h.back x) = x :=
  (LinearEquiv.ofBijective A h.bij).apply_symm_apply x

lemma Tight.left (h : Tight g A) (x : Lattice p I) : h.back (A x) = x :=
  (LinearEquiv.ofBijective A h.bij).symm_apply_apply x

lemma Tight.filtered (h : Tight g A) : Filtered g g h.back := by
  intro n x hx
  obtain ⟨y,_,hb,hy⟩ := h.onto (W:=⊤) (by simp) (by trivial) hx
  rwa [← hy,h.left]

lemma Tight.stable (h : Tight g A) {W : Submodule (padicValSubring p) (Lattice p I)}
    (hw : ∀ x ∈ W, A x ∈ W) (hx : x ∈ W) : h.back x ∈ W := by
  obtain ⟨n,hn⟩ := bound g x
  obtain ⟨y,hy,_,he⟩ := h.onto hw hx hn
  rwa [← he,h.left]

lemma Filtered.comp {A : Map p I J} {B : Map p J K}
    (hb : Filtered v u B) (ha : Filtered g v A) : Filtered g u (B.comp A) :=
  fun n x hx => hb n _ (ha n x hx)

structure Contraction (g : I → ℕ) (v : J → ℕ) (u : K → ℕ) (D : Map p I J) (E : Map p J K)
    extends Thin.Ordered.SplitAt D E where
  rises : Filtered v g up
  falls : Filtered u v down

theorem correct {D : Map p I J} {E : Map p J K} {h : Map p J I} {k : Map p K J}
    (hd : Filtered g v D) (hh : Filtered v g h) (hk : Filtered u v k)
    (hz : ∀ y, E (D y) = 0) (ht : Tight v (D.comp h + k.comp E)) :
    Nonempty (Contraction g v u D E) := by
  let A := D.comp h + k.comp E
  have hs {x : Lattice p J} (hx : E x = 0) : E (ht.back x) = 0 := by
    apply ht.stable (W:=LinearMap.ker E) _ hx
    intro z he
    change E z = 0 at he
    change E (D (h z) + k (E z)) = 0
    rw [he,map_zero,add_zero,hz]
  let H := h.comp (ht.back.comp (ht.back.comp (D.comp h)))
  refine ⟨⟨⟨H,ht.back.comp k,?_⟩,hh.comp (ht.filtered.comp (ht.filtered.comp
    (hd.comp hh))),ht.filtered.comp hk⟩⟩
  intro y
  let z := ht.back (ht.back (D (h y)))
  have he : E z = 0 := hs (hs (hz _))
  have hu : D (h z) = ht.back (D (h y)) := by
    have hx : D (h z) + k (E z) = ht.back (D (h y)) := ht.right _
    rwa [he,map_zero,add_zero] at hx
  change D (h z) + ht.back (k (E y)) = y
  rw [hu,← map_add]
  exact ht.left y
end Stairs
end GammaProg
end
end

/- Layers -/
section
noncomputable section
open Finset GammaDwork GpFruit GpFruit.Rank GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Stairs
variable {p : ℕ} [Fact p.Prime] {I J K L : Type} {g : I → ℕ} {v : J → ℕ} {u : K → ℕ}
open Tate
open Thin.Ordered Thin.Ordered.Slices
structure Floor (I : Type) where
  height : I → ℕ
  cut : ∀ n, Cut I n
  value : ∀ n i, (cut n).height i = height i

namespace Floor
variable (G : Floor I) (V : Floor J) (U : Floor K) {n : ℕ}

abbrev cell (n : ℕ) := ↥(level (G.cut n).weight n)
abbrev Layers (p : ℕ) [Fact p.Prime] (n : ℕ) := G.cell n → padicValSubring p

def idx (i : G.cell n) : I := i.val.val

lemma inject (n : ℕ) : Function.Injective (G.idx (n:=n)) := by
  intro i j he
  exact Subtype.ext (Subtype.ext he)

lemma hit (i : G.cell n) : G.height (G.idx i) = n := by
  have he := (mem_filter.mp i.property).2
  exact (G.value n _).symm.trans he

lemma covers {i : I} (hi : G.height i = n) : ∃ j : G.cell n, G.idx j = i := by
  have hr : (G.cut n).height i = n := (G.value n i).trans hi
  let t : (G.cut n).low := ⟨i,((G.cut n).mem i).mpr hr.le⟩
  exact ⟨⟨t,mem_filter.mpr ⟨mem_univ _,hr⟩⟩,rfl⟩

def crop (p : ℕ) [Fact p.Prime] (n : ℕ) : Lattice p I →ₗ[padicValSubring p] G.Layers p n where
  toFun x i := x (G.idx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma crop_zero {x : Lattice p I} (h : Low G.height n x) : G.crop p n x = 0 :=
  funext fun i => h _ (G.hit i).ge

lemma drop {x : Lattice p I} (h : Low G.height (n+1) x) (he : G.crop p n x = 0) :
    Low G.height n x := by
  intro i hi
  rcases hi.eq_or_lt with h'|h'
  · obtain ⟨j,rfl⟩ := G.covers h'.symm
    exact congrFun he j
  · exact h i h'

def embed (p : ℕ) [Fact p.Prime] (n : ℕ) : G.Layers p n →ₗ[padicValSubring p] Lattice p I :=
  ∑ j, (Finsupp.lsingle (R:=padicValSubring p) (G.idx j)).comp (LinearMap.proj j)

lemma embed_apply (x : G.Layers p n) (i : I) :
    G.embed p n x i = ∑ j, if i = G.idx j then x j else 0 := by
  rw [embed,LinearMap.sum_apply,Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply,eq_comm]

lemma embed_out (x : G.Layers p n) {i : I} (he : G.height i ≠ n) : G.embed p n x i = 0 := by
  rw [embed_apply]
  exact sum_eq_zero fun j _ => ite_eq_right (show i ≠ G.idx j from
    fun h => he (h.symm ▸ G.hit j))

lemma embed_low (x : G.Layers p n) : Low G.height (n+1) (G.embed p n x) :=
  fun _ hi => G.embed_out x (by omega)

lemma crop_embed (x : G.Layers p n) : G.crop p n (G.embed p n x) = x := by
  funext i
  change G.embed p n x (G.idx i) = _
  rw [embed_apply]
  simp [Function.Injective.eq_iff (G.inject n)]

def top (A : Map p I J) (n : ℕ) :
    G.Layers p n →ₗ[padicValSubring p] V.Layers p n :=
  (V.crop p n).comp (A.comp (G.embed p n))

lemma leading {A : Map p I J} (h : Filtered G.height V.height A)
    {x : Lattice p I} (hx : Low G.height (n+1) x) :
    V.crop p n (A x) = G.top V A n (G.crop p n x) := by
  have hl := G.drop (hx.sub (G.embed_low (G.crop p n x))) (by rw [map_sub,crop_embed,sub_self])
  have ht := V.crop_zero (h n _ hl)
  rw [map_sub,map_sub,sub_eq_zero] at ht
  exact ht

def assemble (f : ∀ n, G.Layers p n →ₗ[padicValSubring p] V.Layers p n) : Map p I J :=
  Finsupp.linearCombination (padicValSubring p) fun i =>
    V.embed p (G.height i) (f _ (G.crop p (G.height i) (Finsupp.single i 1)))

variable (f : ∀ n, G.Layers p n →ₗ[padicValSubring p] V.Layers p n)

lemma column (i : I) : G.assemble V f (Finsupp.single i 1) =
    V.embed p (G.height i) (f _ (G.crop p (G.height i) (Finsupp.single i 1))) := by
  rw [assemble,Finsupp.linearCombination_single,one_smul]

lemma valid : Filtered G.height V.height (G.assemble V f) := by
  apply restrict
  intro i j hj
  rw [column]
  exact V.embed_out _ (ne_of_gt hj)

lemma piece (n : ℕ) (x : Lattice p I) :
    V.crop p n (G.assemble V f x) = f n (G.crop p n x) := by
  suffices (V.crop p n).comp (G.assemble V f) = (f n).comp (G.crop p n) from
    DFunLike.congr_fun this x
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  change V.crop p n (G.assemble V f (Finsupp.single i 1)) = f n (G.crop p n (Finsupp.single i 1))
  rw [column]
  by_cases h : G.height i = n
  · subst n; rw [crop_embed]
  have he : G.crop p n (Finsupp.single i 1) = 0 := by
    funext j
    exact Finsupp.single_eq_of_ne (show G.idx j ≠ i from fun e => h (e ▸ G.hit j))
  rw [he,map_zero]
  funext j
  exact V.embed_out _ (by rw [V.hit]; exact Ne.symm h)

def table (A : Map p I J) (n : ℕ) : Matrix (V.cell n) (G.cell n) (padicValSubring p) :=
  fun j i => A (Finsupp.single (G.idx i) 1) (V.idx j)

lemma table_eq (A : Map p I J) (n : ℕ) :
    (G.table V A n).mulVecLin = G.top V A n := by
  apply LinearMap.ext
  intro x
  funext j
  change _ = A (G.embed p n x) (V.idx j)
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum,embed,LinearMap.sum_apply,map_sum,
    Finsupp.finsetSum_apply]
  refine sum_congr rfl fun i _ => ?_
  change A (Finsupp.single (G.idx i) 1) (V.idx j) * x i =
    A (Finsupp.single (G.idx i) (x i)) (V.idx j)
  have he : Finsupp.single (G.idx i) (x i) =
      x i • Finsupp.single (G.idx i) (1:padicValSubring p) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]

lemma table_red (A : Map p I J) (n : ℕ) :
    red (G.table V A n) = block (G.cut n).weight (V.cut n).weight
      (red ((G.cut n).matrix (V.cut n) A)) n := rfl

variable {G V U} {D : Map p I J} {E : Map p J K}

lemma slice (hd : Filtered G.height V.height D) (he : Filtered V.height U.height E)
    (hz : ∀ x, E (D x) = 0) (hs : (G.cut n).Symbols (V.cut n) (U.cut n) D E) :
    Nonempty (SplitAt (G.top V D n) (V.top U E n)) := by
  have hs' : LinearMap.ker (red (V.table U E n)).mulVecLin ≤
      LinearMap.range (red (G.table V D n)).mulVecLin := by
    rw [table_red,table_red]
    exact hs n le_rfl
  refine split_of_residue _ _ _ _ (residue p _) (residue p _) (residue p _)
    (residue_onto _ _) (residue_onto _ _) residue_ker ?_ ?_ ?_ hs'
  · rw [← G.table_eq]
    exact residue_mul _
  · rw [← V.table_eq]
    exact residue_mul _
  · intro x
    change V.top U E n (V.crop p n (D (G.embed p n x))) = 0
    rw [← V.leading U he (hd _ _ (G.embed_low x)),hz,map_zero]

theorem global (hd : Lower G.height V.height D) (he : Lower V.height U.height E)
    (hz : E.comp D = 0) (hs : ∀ n, (G.cut n).Symbols (V.cut n) (U.cut n) D E) :
    Nonempty (Contraction G.height V.height U.height D E) := by
  have hz' (x) : E (D x) = 0 := DFunLike.congr_fun hz x
  let b := fun n => Classical.choice (slice (restrict hd) (restrict he) hz' (hs n))
  let h := V.assemble G fun n => (b n).up
  let k := U.assemble V fun n => (b n).down
  have hh : Filtered V.height G.height h := V.valid G _
  have hk : Filtered U.height V.height k := U.valid V _
  refine correct (restrict hd) hh hk hz' ?_
  intro n x hx
  have hc : Low V.height (n+1) (D (h x)+k (E x)) :=
    ((restrict hd) _ _ (hh _ _ hx)).add (hk _ _ ((restrict he) _ _ hx))
  apply V.drop (hx.sub hc)
  rw [map_sub,sub_eq_zero,map_add,G.leading V (restrict hd) (hh _ _ hx)]
  dsimp only [h,k]
  rw [piece,piece,V.leading U (restrict he) hx]
  exact ((b n).hom _).symm
end Floor
end GammaProg.Stairs
end
end

/- Extend -/
section
noncomputable section
open Finset GammaDwork GpFruit GpFruit.Rank GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Stairs
variable {p : ℕ} [Fact p.Prime] {I J K L : Type} {g : I → ℕ} {v : J → ℕ} {u : K → ℕ}
open Tate
open GammaProg.Joint GammaProg.Splice GammaProg.Poles
abbrev flat (I : Type) : I → PosReal := fun _ => PosReal.one
namespace Floor
variable (G : Floor I) (V : Floor J) (U : Floor K) {n : ℕ}

def mask (p : ℕ) [Fact p.Prime] (n : ℕ) : Joint.Endo p (flat I) :=
  GpFruit.Cut.mask p fun i => G.height i ≤ n

lemma mask_norm (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖G.mask p n‖ ≤ 1 := norm_extend _

lemma idem (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (G.mask p n).comp (G.mask p n) = G.mask p n :=
  ContinuousLinearMap.ext fun x => (GpFruit.Cut.masked (fun i => G.height i ≤ n) x).fixed

lemma bounded {A : Map p I J} (ha : Lower G.height V.height A) (n : ℕ) :
    (V.mask p n).comp ((Tate.extend A).comp (G.mask p n)) =
      (Tate.extend A).comp (G.mask p n) := by
  apply GammaProg.RH.Toric.eq_points
  intro i
  change V.mask p n (Tate.extend A (G.mask p n (basis p i))) = Tate.extend A (G.mask p n (basis p i))
  simp only [mask,GpFruit.Cut.mask_basis]
  split
  · rename_i he
    apply GpFruit.Cut.Live.fixed
    intro j hj
    rw [extend_matrix,ha i j (by omega)]
    rfl
  rw [map_zero,map_zero]

lemma finite (p : ℕ) [Fact p.Prime] (n : ℕ) :
    FiniteDimensional ℂ_[p] (G.mask p n).toLinearMap.range := by
  let C := (G.cut n).low
  let U := (G.mask p n).toLinearMap.range
  let r : U →ₗ[ℂ_[p]] (C → ℂ_[p]) :=
    ⟨⟨fun x i => x.val i.val,fun _ _ => rfl⟩, fun _ _ => rfl⟩
  apply FiniteDimensional.of_injective r
  rintro ⟨x,a,rfl⟩ ⟨y,b,rfl⟩ he
  apply Subtype.ext
  apply WeightedC0.ext
  intro i
  by_cases hi : G.height i ≤ n
  · have hm : i ∈ C := ((G.cut n).mem i).mpr (by rw [G.value];exact hi)
    exact congrFun he ⟨i,hm⟩
  · change G.mask p n a i = G.mask p n b i
    rw [mask,GpFruit.Cut.mask_val,GpFruit.Cut.mask_val,ite_eq_right hi,ite_eq_right hi]

lemma finite_comp (A : Arrow p (flat I) (flat J)) (n : ℕ) :
    FiniteDimensional ℂ_[p] (A.comp (G.mask p n)).toLinearMap.range := by
  have := G.finite p n
  change FiniteDimensional ℂ_[p] (A.toLinearMap.comp (G.mask p n).toLinearMap).range
  rw [LinearMap.range_comp]
  infer_instance

lemma reaches (s : Finset I) : ∀ᶠ n : ℕ in Filter.atTop, ∀ i ∈ s, G.height i ≤ n :=
  Filter.eventually_atTop.2 ⟨s.sup G.height,fun _ hn i hi => (le_sup hi).trans hn⟩

lemma eventually_close (A : Arrow p (flat J) (flat I)) (ha : IsNuclear A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ‖A - (G.mask p n).comp A‖ ≤ ε := by
  have hf := (ha.eventually (gt_mem_nhds hε))
  let s := (Filter.eventually_cofinite.mp hf).toFinset
  filter_upwards [G.reaches s] with n hn
  have he : G.mask p n = truncProj (G.cut n).low := by
    apply ContinuousLinearMap.ext
    intro x
    apply WeightedC0.ext
    intro i
    rw [truncProj_apply,mask,GpFruit.Cut.mask_val,(G.cut n).mem,G.value]
  rw [he]
  apply norm_sub_truncProj_comp_le _ _ hε.le
  intro i hi
  by_contra hh
  exact hi (((G.cut n).mem i).mpr (by rw [G.value];apply hn i;simpa [s] using not_lt.mpr (le_of_not_ge hh)))

end Floor
namespace Contraction
variable {D : Map p I J} {E : Map p J K}
  (s : Contraction g v u D E)

include s in
lemma lifted (y : Ball p J) :
    Tate.extend D (Tate.extend s.up y) + Tate.extend s.down (Tate.extend E y) = y := by
  have he : D.comp s.up + s.down.comp E = LinearMap.id := LinearMap.ext s.hom
  have h := congrArg Tate.extend he
  rw [extend_add,extend_comp,extend_comp,extend_id] at h
  exact DFunLike.congr_fun h y

lemma analytic {C : Arrow p (flat I) (flat J)} {A : Arrow p (flat J) (flat K)}
    (hn : ‖C‖ ≤ 1) (hm : ‖A‖ ≤ 1) (hz : E.comp D = 0)
    (h₁ : ∀ z, Tate.extend E (C z) + A (Tate.extend D z) = 0)
    (h₂ : ∀ z, A (C z) = 0) :
    Contract (Tate.extend D) C (Tate.extend E) A (Tate.extend s.up) (Tate.extend s.down) := by
  refine ⟨norm_extend _,hn,norm_extend _,hm,norm_extend _,norm_extend _,s.lifted,?_,h₁,h₂⟩
  intro z
  rw [← ContinuousLinearMap.comp_apply,← extend_comp,hz,extend_zero]
  rfl

end Contraction
end GammaProg.Stairs
end
end

/- WholeCut -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

open GammaDwork Finset Equiv GpFruit.Rank
open GpFruit.Rank.Tate (Ball Lattice Lower Travel basis)
open GpFruit.Thin.Ordered.Slices (Cut)
open GpFruit.Fiber.Koszul (parity)
open GammaProg.Stairs
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube
open Flat
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t n m k : ℕ}

namespace Body

def room (J : Type) [Fintype J] [LinearOrder J] (w : Heights X) (t : ℕ) :
    Floor (Whole J X t) where
  height := fun z => w.h t z.2
  cut H :=
    { height := fun z => w.h t z.2
      low := marks (Face J t) (w.finite t H).toFinset
      mem z := by simp only [marks,mem_product,mem_univ,true_and,Set.Finite.mem_toFinset]; rfl }
  value _ _ := rfl

lemma finite (J : Type) [Fintype J] [LinearOrder J] (w : Heights X) (t h : ℕ) :
    {z : Whole J X t | (room J w t).height z ≤ h}.Finite :=
  (Set.finite_univ.prod (w.finite t h)).subset fun _ hz => ⟨Set.mem_univ _,hz⟩

lemma at_face (I L : Face J t) (a : X t) :
    get L (basis p (I,a)) = if L = I then basis p a else 0 := by
  rw [← Flat.basis_pair]
  split
  · subst L;rw [get_put]
  · exact get_other ‹_› _

variable {w : Heights X} {C : Data p J X} (s : Integral C w)
include s in
theorem bounded (t : ℕ) :
    Bounded (room J w (t+1)).height (room J w t).height (C.lower t) := by
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩
    rw [← get_apply v,C.lower_apply,WeightedC0.sum_apply]
    apply sum_unit
    intro i
    by_cases hi : i ∈ v.val
    · rw [C.edge_in _ _ hi,WeightedC0.zero_apply,norm_zero]
      exact zero_le_one
    rw [C.edge_out _ _ hi,at_face,WeightedC0.smul_apply,norm_mul,parity_unit,one_mul]
    split
    · exact (s.edge t i).norm a b
    · rw [map_zero,WeightedC0.zero_apply,norm_zero]
      exact zero_le_one
  · rintro ⟨u,a⟩ ⟨v,b⟩ hab
    rw [← get_apply v,C.lower_apply,WeightedC0.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ v.val
    · rw [C.edge_in _ _ hi,WeightedC0.zero_apply]
    rw [C.edge_out _ _ hi,at_face,WeightedC0.smul_apply]
    split
    · rw [(s.edge t i).lower a b hab,mul_zero]
    · rw [map_zero,WeightedC0.zero_apply,mul_zero]

def integral (t : ℕ) : Map p (Whole J X (t+1)) (Whole J X t) :=
  Bounded.integral (finite J w t) (bounded s t)

lemma lower (t : ℕ) :
    Lower (room J w (t+1)).height (room J w t).height (integral s t) :=
  Bounded.integral_lower _ _

lemma recover (t : ℕ) : Tate.extend (integral s t) = C.lower t := Bounded.recover _ _

lemma square (t : ℕ) : (integral s t).comp (integral s (t+1)) = 0 := by
  apply extend_faithful
  rw [Tate.extend_comp,recover,recover]
  exact ContinuousLinearMap.ext (C.lower_square t)

lemma entry (t : ℕ) (a b) :
    (integral s t (Finsupp.single a 1) b : ℂ_[p]) = C.lower t (basis p a) b :=
  Bounded.entry _ _ a b
end Body
end GpFruit.Nuclear.Cube
end
end

/- Unmark -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

open GammaDwork Finset GpFruit.Rank.Tate GpFruit.Thin.Ordered
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube.Body
open GpFruit.Nuclear.Cube.Bridge (Letters heights measure arrow Agree parity_map val_sum relations mem_relations)
open Flat GpFruit.Thin.Ordered.Slices
variable {A B J K : Type} [Fintype A] [Fintype B] [Field K]
    {p : ℕ} [Fact p.Prime] {t k H h : ℕ}
    [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}
    (A₀ : Integral C (heights B A)) (φ : padicValSubring p →+* K)

abbrev Stratum (B A J : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J]
    (t H h : ℕ) :=
  ↥(level ((room J (heights B A) t).cut H).weight h)

abbrev Layer (B A J K : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J]
    (t H h : ℕ) := Stratum B A J t H h → K

lemma atom_height (a : Stratum B A J t H h) :
    measure B A t a.val.val.2 = h := (mem_filter.mp a.property).2

def point (u : Face J t) (x : Letters B A t) (hx : measure B A t x = h)
    (hh : h ≤ H) : Stratum B A J t H h :=
  ⟨⟨(u,x),(((room J (heights B A) t).cut H).mem _).mpr (hx.le.trans hh)⟩,
    mem_filter.mpr ⟨mem_univ _,hx⟩⟩

lemma point_eta (a : Stratum B A J t H h) (hh : h ≤ H) :
    point a.val.val.1 a.val.val.2 (atom_height a) hh = a := rfl

def pick (u : Face J t) (v : Layer B A J K t H h) :
    Model.Dict (Sigil.shelves B) A K t :=
  ∑ a : Stratum B A J t H h,
    v a • if u = a.val.val.1 then unitVec K a.val.val.2 else 0

lemma pick_apply (u : Face J t) (v : Layer B A J K t H h)
    (x : Letters B A t) (hx : measure B A t x = h) (hh : h ≤ H) :
    pick u v x = v (point u x hx hh) := by
  rw [pick,Finsupp.finsetSum_apply,sum_eq_single_of_mem (point u x hx hh) (mem_univ _)]
  · simp [point,unitVec]
  intro a _ ha
  split
  · rename_i hu
    have hne : a.val.val.2 ≠ x := fun he => ha (Subtype.ext (Subtype.ext (Prod.ext hu.symm he)))
    rw [Finsupp.smul_apply,unitVec,Finsupp.single_eq_of_ne hne.symm,smul_zero]
  rw [smul_zero,Finsupp.zero_apply]

lemma pick_pure (u : Face J t) (v : Layer B A J K t H h) :
    Model.Pure (Model.weight (Sigil.shelves B) t) h (pick u v) := by
  intro x hx
  by_contra hn
  apply hx
  rw [pick,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro a _
  split
  · have hne : x ≠ a.val.val.2 := fun he => hn (he.symm ▸ atom_height a)
    rw [Finsupp.smul_apply,unitVec,Finsupp.single_eq_of_ne hne,smul_zero]
  rw [smul_zero,Finsupp.zero_apply]

lemma pick_single (u : Face J t) (z : Stratum B A J t H h) :
    pick u (Pi.single z (1 : K)) =
      if u = z.val.val.1 then unitVec K z.val.val.2 else 0 := by
  rw [pick,sum_eq_single_of_mem z (mem_univ _),Pi.single_eq_same,one_smul]
  exact fun a _ ha => by rw [Pi.single_eq_of_ne ha,zero_smul]

def face (M : Finset J) (hm : M.card = k) : Face J (0+k) := ⟨M,by omega⟩

def decode (v : Layer B A J K (0+k) H h) : Model.Chain (Sigil.shelves B) A J K 0 k :=
  fun M => if hm : M.card = k then pick (face M hm) v else 0

lemma decode_cell (v : Layer B A J K (0+k) H h)
    (M : Finset J) (hm : M.card = k) :
    decode v M = pick (face M hm) v := by rw [decode,dite_eq_left hm]

lemma decode_level (v : Layer B A J K (0+k) H h) :
    Model.Level (Sigil.shelves B) 0 h k (decode v) := by
  constructor
  · exact fun M he => by rw [decode,dite_eq_right he]
  intro M x hx
  by_cases hm : M.card = k
  · rw [decode_cell v M hm] at hx
    exact pick_pure _ v x hx
  rw [decode,dite_eq_right hm,Finsupp.zero_apply] at hx
  exact (hx rfl).elim

def encode (y : Model.Chain (Sigil.shelves B) A J K 0 k) (H h : ℕ) : Layer B A J K (0+k) H h :=
  fun a => y a.val.val.1.val a.val.val.2

lemma encode_decode (v : Layer B A J K (0+k) H h) (hh : h ≤ H) :
    encode (decode v) H h = v := by
  funext a
  have he := a.val.val.1.property
  rw [encode,decode_cell v _ (show a.val.val.1.val.card = k by omega)]
  exact pick_apply a.val.val.1 v _ (atom_height a) hh

lemma decode_encode (y : Model.Chain (Sigil.shelves B) A J K 0 k) (hh : h ≤ H)
    (hy : Model.Level (Sigil.shelves B) 0 h k y) :
    decode (encode y H h) = y := by
  funext M
  by_cases hm : M.card = k
  · ext x
    by_cases hx : measure B A (0+k) x = h
    · rw [decode_cell _ _ hm,pick_apply _ _ x hx hh];rfl
    have h₁ := (decode_level (encode y H h)).2 M x
    have h₂ := hy.2 M x
    exact (not_ne_iff.mp (mt h₁ hx)).trans (not_ne_iff.mp (mt h₂ hx)).symm
  rw [decode,dite_eq_right hm,hy.1 M hm]

def read (B A J K : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J] [Field K]
    (k H h : ℕ) : Layer B A J K (0+k) H h →ₗ[K] Model.Chain (Sigil.shelves B) A J K 0 k := by
  refine ⟨⟨fun v => decode v,?_⟩,?_⟩
  · intro x y
    funext M
    simp only [Pi.add_apply,decode,pick]
    split
    · simp only [add_smul,sum_add_distrib]
    · rw [add_zero]
  intro a x
  funext M
  simp only [Pi.smul_apply,decode,pick,RingHom.id_apply]
  split
  · simp only [smul_eq_mul,← smul_smul,← Finset.smul_sum]
  · rw [smul_zero]

def symbol (t H h : ℕ) :
    Layer B A J K (t+1) H h →ₗ[K] Layer B A J K t H h :=
  let U := (room J (heights B A) (t+1)).cut H
  let V := (room J (heights B A) t).cut H
  (block U.weight V.weight ((U.matrix V (integral A₀ t)).map φ) h).mulVecLin

lemma symbol_single (z : Stratum B A J (t+1) H h)
    (u : Stratum B A J t H h) :
    symbol A₀ φ t H h (Pi.single z 1) u =
      φ (integral A₀ t (unitVec (padicValSubring p) z.val.val) u.val.val) := by
  simp only [symbol,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

variable (M : Finset J) (hm : M.card = k)
    (u : Face J (0+k+1))

lemma on_edge (i : J) (hi : i ∉ M) (a : Letters B A (0+k+1))
    (x : Letters B A (0+k)) :
    C.edge (face M hm) i (basis p (u,a)) x =
      (padicValSubring p).subtype (parity (padicValSubring p) i M *
        if insert i M = u.val then arrow A₀ (0+k) i (unitVec _ a) x else 0) := by
  rw [C.edge_out _ _ (show i ∉ (face M hm).val from hi),at_face,WeightedC0.smul_apply]
  have he : above (face M hm) i hi = u ↔ insert i M = u.val := Subtype.ext_iff
  rw [map_mul (padicValSubring p).subtype,parity_map]
  simp only [he]
  split
  · exact congrArg (parity ℂ_[p] i M * ·)
      (Bounded.entry ((heights B A).finite _) (A₀.edge _ i) a x).symm
  rw [map_zero,WeightedC0.zero_apply,map_zero]
  rfl

lemma matrix_cell (a : Letters B A (0+k+1))
    (x : Letters B A (0+k)) :
    integral A₀ (0+k) (unitVec _ (u,a)) (face M hm,x) =
      ∑ i ∈ univ \ M, parity (padicValSubring p) i M *
        if insert i M = u.val then arrow A₀ (0+k) i (unitVec _ a) x else 0 := by
  apply Subtype.ext
  rw [unitVec,entry,← get_apply,C.lower_apply,WeightedC0.sum_apply]
  rw [← sum_subset (subset_univ (univ \ M)) (by
    intro i h hl
    have hi : i ∈ M := by simpa [h] using hl
    rw [C.edge_in _ _ (show i ∈ (face M hm).val from hi),WeightedC0.zero_apply])]
  rw [val_sum]
  apply sum_congr rfl
  exact fun i hi => on_edge A₀ M hm u i (mem_sdiff.mp hi).2 a x

set_option maxHeartbeats 800000 in
lemma pick_symbol (z : Stratum B A J (0+k+1) H h) (hh : h ≤ H) :
    pick (face M hm) (symbol A₀ φ (0+k) H h (Pi.single z 1)) =
      ∑ i ∈ univ \ M, parity K i M •
        if insert i M = z.val.val.1.val then
          Sigil.portion φ (measure B A (0+k)) h
            (arrow A₀ (0+k) i (unitVec _ z.val.val.2))
        else 0 := by
  ext x
  rw [Finsupp.finsetSum_apply]
  by_cases hx : measure B A (0+k) x = h
  · rw [pick_apply _ _ _ hx hh,symbol_single]
    change φ (integral A₀ (0+k) (unitVec _ (z.val.val.1,z.val.val.2))
      (face M hm,x)) = _
    rw [matrix_cell,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,parity_map,Finsupp.smul_apply,smul_eq_mul]
    split
    · rw [Sigil.portion_apply,ite_eq_left hx]
    · rw [map_zero,Finsupp.zero_apply]
  have hz := pick_pure (face M hm) (symbol A₀ φ (0+k) H h
    (Pi.single z 1)) x
  rw [not_ne_iff.mp (mt hz hx)]
  symm
  apply sum_eq_zero
  intro i _
  rw [Finsupp.smul_apply]
  split
  · rw [Sigil.portion_apply,ite_eq_right hx,smul_zero]
  · rw [Finsupp.zero_apply,smul_zero]


variable {A₀ φ} {D : Model.Arrows (Sigil.shelves B) K J} {β : J → K}

lemma picked_unit (z : Stratum B A J (0+k+1) H h) (M : Finset J)
    (hm : M.card = k+1) :
    decode (k:=k+1) (Pi.single z (1:K)) M =
      if M = z.val.val.1.val then unitVec K z.val.val.2 else 0 := by
  rw [decode_cell _ M hm]
  have he : face M hm = z.val.val.1 ↔ M = z.val.val.1.val := Subtype.ext_iff
  have hh := pick_single (K:=K) (face M hm) z
  simp only [he] at hh
  refine Eq.trans (congrArg (pick (face M hm)) ?_) hh
  congr 1
  all_goals exact Subsingleton.elim _ _

set_option maxHeartbeats 700000 in
lemma compare_single (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (z : Stratum B A J (0+k+1) H h) (M : Finset J) :
    decode (symbol A₀ φ (0+k) H h (Pi.single z 1)) M -
      Model.boundary (Sigil.shelves B) D β 0 k (decode (k := k+1) (Pi.single z 1)) M ∈
      Bridge.relations B A K (0+k) := by
  rw [Model.boundary_apply]
  by_cases hm : M.card = k
  · rw [decode_cell _ _ hm,pick_symbol _ _ _ _ _ hh,← sum_sub_distrib]
    apply Submodule.sum_mem
    intro i hi
    have hi' := (mem_sdiff.mp hi).2
    have hmi : (insert i M).card = k+1 := by rw [card_insert_of_notMem hi',hm]
    rw [picked_unit z _ hmi]
    by_cases e : insert i M = z.val.val.1.val
    · rw [ite_eq_left e,ite_eq_left e,← smul_sub]
      apply Submodule.smul_mem
      have hcard := card_le_univ z.val.val.1.val
      rw [z.val.val.1.property,hc] at hcard
      have hx := ha _ (Nat.le_of_succ_le_succ hcard) i z.val.val.2
        ((atom_height z).le.trans hh)
      rw [atom_height z] at hx
      exact (Bridge.mem_relations _).mpr hx
    · rw [ite_eq_right e,ite_eq_right e]
      simp only [smul_zero,map_zero,sub_zero]
      exact Submodule.zero_mem _
  rw [(decode_level _).1 M hm,sum_eq_zero,sub_zero]
  · exact Submodule.zero_mem _
  intro i hi
  have hne : (insert i M).card ≠ k+1 := by
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2]
    exact fun he => hm (Nat.succ.inj he)
  rw [(decode_level (k := k+1) (Pi.single z (1 : K))).1 _ hne,map_zero,smul_zero]

set_option maxHeartbeats 850000 in
lemma compare (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (v : Layer B A J K (0+k+1) H h) (M : Finset J) :
    Model.Vanishes (Sigil.shelves B) (0+k)
      (decode (symbol A₀ φ (0+k) H h v) M -
        Model.boundary (Sigil.shelves B) D β 0 k (decode (k := k+1) v) M) := by
  let Ψ := read B A J K k H h
  let Φ := read B A J K (k+1) H h
  let P := Model.boundary (A := A) (Sigil.shelves B) D β 0 k
  let G := Ψ.comp (symbol A₀ φ (0+k) H h) - P.comp Φ
  apply (Bridge.mem_relations _).mp
  change G v M ∈ _
  let e := Pi.basisFun K (Stratum B A J (0+k+1) H h)
  rw [← e.sum_repr v,map_sum,Finset.sum_apply]
  apply Submodule.sum_mem
  intro z _
  rw [map_smul,Pi.smul_apply]
  apply Submodule.smul_mem
  rw [show e z = Pi.single z 1 from Pi.basisFun_apply _ _ _]
  exact compare_single hc ha hh z M

lemma exact_layer (hc : Fintype.card J = Fintype.card B + 1)
    (ha : Agree A₀ φ D β H) (hh : h ≤ H)
    (he : GammaProg.Full.ExactAll (Sigil.shelves B) D β A h) (k : ℕ) :
    (symbol A₀ φ (0+k) H h).ker ≤ (symbol A₀ φ (0+k+1) H h).range := by
  intro v hv
  change symbol A₀ φ (0+k) H h v = 0 at hv
  by_cases hk : k < Fintype.card J
  · have hz : Model.Cycle (Sigil.shelves B) D β 0 k (decode (k:=k+1) v) := by
      intro M
      have hm := (Bridge.mem_relations _).mpr (compare (k:=k) hc ha hh v M)
      have ht : decode (B:=B) (A:=A) (K:=K) (J:=J) (k:=k) (H:=H) (h:=h) 0 =
          0 := (read B A J K k H h).map_zero
      rw [hv,ht,Pi.zero_apply,zero_sub,neg_mem_iff] at hm
      exact (Bridge.mem_relations _).mp hm
    obtain ⟨y,hy,hl⟩ := he k hk _ (decode_level _ ) hz
    let r := symbol A₀ φ (0+k+1) H h (encode (k:=k+2) y H h)
    refine ⟨encode (k:=k+2) y H h,?_⟩
    have ht : decode (k:=k+1) r = decode (k:=k+1) v := by
      funext M
      have hm := compare (k:=k+1) hc ha hh (encode (k:=k+2) y H h) M
      rw [decode_encode y hh hy,hl] at hm
      exact sub_eq_zero.mp hm
    exact (encode_decode (k:=k+1) r hh).symm.trans (by rw [ht,encode_decode (k:=k+1) v hh])
  · refine ⟨0,?_⟩
    funext a
    have hg := card_le_univ a.val.val.1.val
    rw [a.val.val.1.property] at hg
    omega

theorem compatible {D' : Model.Arrows (Sigil.shelves B) (PadicResidueField p) J}
    {β' : J → PadicResidueField p} (hc : Fintype.card J = Fintype.card B + 1)
    (ha : ∀ H, Agree A₀ (padicRed p) D' β' H)
    (he : ∀ h, GammaProg.Full.ExactAll (Sigil.shelves B) D' β' A h) (k : ℕ) :
    Nonempty (GammaProg.Stairs.Contraction
      (room J (heights B A) (k+2)).height (room J (heights B A) (k+1)).height
        (room J (heights B A) k).height (integral A₀ (k+1)) (integral A₀ k)) := by
  refine GammaProg.Stairs.Floor.global (G:=room J (heights B A) (k+2))
    (V:=room J (heights B A) (k+1)) (U:=room J (heights B A) k)
    (lower _ _) (lower _ _) (square _ _) ?_
  intro n h hh
  have ht := exact_layer hc (ha n) hh (he h) k
  rw [zero_add] at ht
  exact ht
end GpFruit.Nuclear.Cube.Body
end
end

/- Origin -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage

open Silent.Tate (Noninc cross_noninc cross_lift)
open Nuclear.Cube (Bounded Data Integral)
open Nuclear.Cube.Bridge (Letters heights measure)
open Rank.Tate (Lattice unitVec includeFinite)
open Thin.Ordered

variable {p t : ℕ} [Fact p.Prime] {A B K : Type} [Field K]
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable (φ : padicValSubring p →+* K)

theorem preliminary_all (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (preliminary A hb S ht i (unitVec _ x)) =
      Model.edge (Sigil.shelves B) (stencil hb S φ) (fun i => φ (Pivot.tc (S.β i))) A t i (unitVec K x) := by
  rw [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply]
  change _ = Model.lift _ _ _ (inked hb S φ t (some i)) _ -
    φ (Pivot.tc (S.β i)) • Model.lift _ _ _ (inked hb S φ t none) _
  rw [← plainEntry_top A hb S φ ht,← plainEntry_top A hb S φ ht]
  apply Finsupp.ext
  intro y
  simp only [Sigil.portion_apply,preliminary,LinearMap.sub_apply,LinearMap.smul_apply,
    Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,map_sub,map_mul]
  by_cases hj : measure B A t y = measure B A (t+1) x <;> simp [hj]


theorem finalEntry_all (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Model.Vanishes (Sigil.shelves B) t
      (Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (finalEntry A hb S t i (unitVec _ x)) -
       Model.edge (Sigil.shelves B) (stencil hb S φ) (fun i => φ (Pivot.tc (S.β i))) A t i (unitVec K x)) := by
  rw [← preliminary_all A hb S φ ht i x]
  cases t with
  | zero =>
    exact Silent.Tate.portion_vanish φ _ _ (finalEntry_trim A hb S ht i x) _
  | succ t =>
    have he : finalEntry A hb S (t+1) i (unitVec _ x) =
        preliminary A hb S ht i (unitVec _ x) := by
      apply Finsupp.ext
      intro y
      apply Subtype.ext
      have eq := DFunLike.congr_fun (finalEntry_trim A hb S ht i x) y
      rw [← Rank.Tate.include_apply,← Rank.Tate.include_apply]
      exact eq
    rw [he,sub_self]
    rfl

variable [LinearOrder (Option B)] {A}


theorem agree_all {C : Data p (Option B) (Letters B A)} (hc : C.D = modelDiff A hb S)
    (ok : Integral C (heights B A)) (H : ℕ) :
    Nuclear.Cube.Bridge.Agree ok φ (stencil hb S φ) (fun i => φ (Pivot.tc (S.β i))) H := by
  intro t ht i x _
  have he : C.D t i = Rank.Tate.extend (finalEntry A hb S t i) := by
    rw [hc]
    exact (Bounded.recover _ _).symm
  rw [Nuclear.Cube.Bridge.arrow_eq ok t i he]
  exact finalEntry_all A hb S φ (Nat.succ_le_succ ht) i x

open Nuclear.Cube GammaProg.Stairs
variable {d l : ℕ} (e : A ≃ Fin d ⊕ Fin l)

def shrink (S : Stage p B) (a : Bar p) : Stage p B := { S with β := fun i => a*S.β i }

lemma shrink_scalar (i : Option B) (a : Bar p) :
    (S.shrink a).scalar i = teichLift p a * S.scalar i := teichLift_mul _ _

lemma shrink_one : S.shrink 1 = S := by simp [shrink]

lemma shrink_zero (i : Option B) : (S.shrink 0).scalar i = 0 := by
  rw [shrink_scalar,teichLift_zero,zero_mul]

def originData (S : Stage p B) := modelStill e hb (S.shrink 0)

def initial (A B : Type) [Fintype A] [Fintype B] [LinearOrder (Option B)] (t : ℕ) := Body.room (Option B) (heights B A) t

abbrev core (S : Stage p B) (t : ℕ) :=
  Body.integral (edgeIntegral hb (S.shrink 0) (C:=originData hb e S) rfl) t

theorem contraction (t : ℕ) :
    Nonempty (Contraction (initial A B (t+2)).height (initial A B (t+1)).height
      (initial A B t).height (core hb e S (t+1)) (core hb e S t)) := by
  let T := S.shrink 0
  let ok : Integral (originData hb e S) (heights B A) := edgeIntegral hb T rfl
  have hg := agree_all hb T (padicRed p) (C:=originData hb e S) rfl ok
  have hu : (fun i => padicRed p (Pivot.tc (T.β i))) = 0 := by
    funext i
    have ht : Pivot.tc (T.β i) = 0 := Subtype.ext (S.shrink_zero i)
    rw [ht,map_zero,Pi.zero_apply]
  rw [hu] at hg
  exact Body.compatible Fintype.card_option hg
    (GammaProg.Full.exact_all A (Fiber.Symbol.alpha_nodes (padicRed p) T)
      (Or.inr rfl) Fintype.card_option hb (GammaProg.Full.shelves_valid B)
      (stencil_correct hb T (padicRed p))) t

end GpFruit.Stage
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Corners
section
/- Variant -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

def scaled (b : ℂ_[p]) (t : ℕ) (i : Option B) : Maps p A B (t+1) t :=
  if ht : t+1 ≤ Fintype.card B+1 then
    modelLane A hb S ht (some i) - (b * S.scalar i) • modelLane A hb S ht none
  else 0

lemma scaled_apply (b : ℂ_[p]) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Sheet p A B (t+1)) :
    scaled A hb S b t i x =
      modelLane A hb S ht (some i) x - (b * S.scalar i) • modelLane A hb S ht none x := by
  rw [scaled,dite_eq_left ht]
  rfl

theorem scaled_comm (b : ℂ_[p]) (t : ℕ) (i j : Option B) (x : Sheet p A B (t+2)) :
    scaled A hb S b t i (scaled A hb S b (t+1) j x) = scaled A hb S b t j (scaled A hb S b (t+1) i x) := by
  by_cases ht : t+2 ≤ Fintype.card B+1
  · have hl : t+1 ≤ Fintype.card B+1 := by omega
    simp only [scaled_apply A hb S b hl,scaled_apply A hb S b ht,map_sub,map_smul,smul_sub]
    rw [modelLane_comm A hb S ht (some i) (some j),modelLane_comm A hb S ht (some i) none,
      modelLane_comm A hb S ht none (some j),smul_comm (b * S.scalar i) (b * S.scalar j)]
    abel
  have he (k) : scaled A hb S b (t+1) k = 0 := dite_eq_right ht
  rw [he,he,zero_apply,map_zero,map_zero]

lemma scaled_perm (b : ℂ_[p]) (t : ℕ) (i : Option B) (σ : Perm A) (x : Sheet p A B (t+1)) :
    permute A p B t σ (scaled A hb S b t i x) =
      scaled A hb S b t i (permute A p B (t+1) σ x) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [scaled_apply A hb S b ht,scaled_apply A hb S b ht,map_sub,map_smul,modelLane_perm,modelLane_perm]
  simp [scaled,ht]


lemma origin_step (ht : t+1 ≤ Fintype.card B+1) (i : Option B) :
    scaled A hb S 0 t i = modelLane A hb S ht (some i) := by
  rw [scaled,dite_eq_left ht,zero_mul,zero_smul,sub_zero]

lemma affine (b : ℂ_[p]) (t : ℕ) (i : Option B) :
    scaled A hb S b t i = scaled A hb S 0 t i -
      b • (scaled A hb S 0 t i - modelDiff A hb S t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [origin_step A hb S ht,scaled,dite_eq_left ht,modelDiff,dite_eq_left ht,sub_sub_cancel,mul_smul]
  simp only [scaled,modelDiff,dite_eq_right ht,sub_zero,smul_zero]

lemma origin_bounded (t : ℕ) (i : Option B) :
    Bounded (measure B A (t+1)) (measure B A t) (scaled A hb S 0 t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [origin_step A hb S ht]
    exact modelLane_bounded A hb S ht _
  rw [scaled,dite_eq_right ht]
  exact ⟨fun _ _ => by change ‖(0:ℂ_[p])‖ ≤ 1;simp,fun _ _ _ => rfl⟩

variable {A} [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

lemma scaled_proj (b : ℂ_[p]) (t : ℕ) (i : Option B) (x : Sheet p A B (t+1)) :
    project e p B t (scaled A hb S b t i x) = scaled A hb S b t i (project e p B (t+1) x) := by
  simp only [project,Nuclear.average_apply,acting_apply,scaled_perm,map_smul,map_sum]

def family (b : ℂ_[p]) : Data p (Option B) (Letters B A) :=
  Data.resting (scaled A hb S b) (project e p B)
    (scaled_comm A hb S b) (fun _ => project_idem e) (scaled_proj hb S e b)

lemma family_one : family hb S e 1 = modelStill e hb S := by
  have he : scaled A hb S 1 = modelDiff A hb S := by
    funext t i
    simp only [scaled,modelDiff,one_mul]
  simp only [family,modelStill,Data.resting,he]

def family_zero : Integral (family hb S e 0) (heights B A) :=
  ⟨origin_bounded A hb S⟩

def baseD (t : ℕ) := Body.integral (family_zero hb S e) t
def gradD (t : ℕ) := Body.integral (edgeIntegral hb S (C:=modelStill e hb S) rfl) t

lemma base_eq (t : ℕ) :
    Rank.Tate.extend (baseD hb S e t) = (family hb S e 0).lower t := Body.recover _ _

lemma grad_eq (t : ℕ) :
    Rank.Tate.extend (gradD hb S e t) = (modelStill e hb S).lower t := Body.recover _ _

lemma initial_input (t : ℕ) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Rank.Tate.includeFinite (Bridge.arrow (family_zero hb S e) t i (Rank.Tate.unitVec _ x)) =
      trim p A B t (Rank.Tate.includeFinite (plainEntry A hb S ht (some i) (Rank.Tate.unitVec _ x))) := by
  have he : Rank.Tate.extend (Bridge.arrow (family_zero hb S e) t i) = scaled A hb S 0 t i :=
    Bounded.recover _ _
  erw [← Rank.Tate.extend_basis (Bridge.arrow (family_zero hb S e) t i) x,he,
    origin_step A hb S ht,plainEntry_apply]
  rfl

theorem origin_agree {K : Type} [Field K] (φ : padicValSubring p →+* K) (H : ℕ) :
    Bridge.Agree (family_zero hb S e) φ (stencil hb S φ) 0 H := by
  intro t ht i x _
  have hh := Nat.succ_le_succ ht
  rw [Thin.Ordered.Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,Pi.zero_apply,zero_smul,sub_zero]
  change Thin.Ordered.Model.Vanishes _ _ (_ -
    Thin.Ordered.Model.lift _ _ _ (inked hb S φ t (some i)) (Rank.Tate.unitVec K x))
  rw [← plainEntry_top A hb S φ hh]
  cases t with
  | zero => exact Silent.Tate.portion_vanish φ _ _ (initial_input hb S e 0 hh i x) _
  | succ t =>
    have he : Bridge.arrow (family_zero hb S e) (t+1) i (Rank.Tate.unitVec _ x) =
        plainEntry A hb S hh (some i) (Rank.Tate.unitVec _ x) := by
      apply Finsupp.ext
      intro y
      apply Subtype.ext
      have eq := DFunLike.congr_fun (initial_input hb S e _ hh i x) y
      rw [← Rank.Tate.include_apply,← Rank.Tate.include_apply]
      exact eq
    rw [he,sub_self]
    rfl

theorem family_contraction (t : ℕ) :
    Nonempty (Contraction (initial A B (t+2)).height (initial A B (t+1)).height
      (initial A B t).height (baseD hb S e (t+1)) (baseD hb S e t)) :=
  Body.compatible Fintype.card_option (origin_agree hb S e (padicRed p))
    (Full.exact_all A (Fiber.Symbol.alpha_nodes (padicRed p) S)
      (Or.inr rfl) Fintype.card_option hb (Full.shelves_valid B)
      (stencil_correct hb S (padicRed p))) t

abbrev Room (A B : Type) [Fintype B] [LinearOrder (Option B)] (t : ℕ) :=
  Whole (Option B) (Letters B A) t

lemma affine_edge (I : Face (Option B) t) (i : Option B) (b : ℂ_[p])
    (x : Rank.Tate.Ball p (Room A B (t+1))) :
    (family hb S e b).edge I i x =
      (family hb S e 0).edge I i x -
      b • ((family hb S e 0).edge I i x - (modelStill e hb S).edge I i x) := by
  by_cases h : i ∈ I.val
  · rw [Data.edge_in _ _ _ h,Data.edge_in _ _ _ h,Data.edge_in _ _ _ h,
      sub_zero,smul_zero,sub_zero]
  have hd : (family hb S e b).D t i = (family hb S e 0).D t i -
      b • ((family hb S e 0).D t i - (modelStill e hb S).D t i) := affine A hb S b t i
  rw [Data.edge_out _ _ _ h,Data.edge_out _ _ _ h,Data.edge_out _ _ _ h,hd,
    sub_apply,smul_apply,sub_apply,smul_sub,smul_comm _ b,smul_sub]

def delta (t : ℕ) := (family hb S e 0).lower t - (modelStill e hb S).lower t

lemma affine_body (t : ℕ) (b : ℂ_[p]) (x : Rank.Tate.Ball p (Room A B (t+1))) :
    (family hb S e b).lower t x =
      (family hb S e 0).lower t x - b • delta hb S e t x := by
  apply Flat.ext
  intro I
  rw [delta,sub_apply,map_sub,map_smul,map_sub,Data.lower_apply,Data.lower_apply,
    Data.lower_apply]
  simp only [affine_edge hb S e (b:=b),sum_sub_distrib,← Finset.smul_sum]

lemma delta_square (t : ℕ) (x : Rank.Tate.Ball p (Room A B (t+2))) :
    (family hb S e 0).lower t (delta hb S e (t+1) x) +
      delta hb S e t ((family hb S e 0).lower (t+1) x) = 0 ∧
      delta hb S e t (delta hb S e (t+1) x) = 0 := by
  let D := (family hb S e 0).lower
  let E := delta hb S e
  let y := D t (E (t+1) x) + E t (D (t+1) x)
  let v := E t (E (t+1) x)
  have h (b : ℂ_[p]) (hb' : b ≠ 0) : y = b • v := by
    have he := (family hb S e b).lower_square t x
    rw [affine_body,affine_body hb S e (t+1) b,map_sub,map_sub,map_smul,map_smul,Data.lower_square] at he
    apply smul_right_injective _ hb'
    dsimp only [y,v,D,E]
    rw [smul_add]
    rw [smul_sub,zero_sub,sub_eq_zero] at he
    exact eq_of_sub_eq_zero (by rw [add_sub_assoc,← he,add_neg_cancel])
  have hv := h 1 one_ne_zero
  rw [one_smul] at hv
  have hu := h 2 (by norm_num)
  rw [two_smul,hv] at hu
  have ht := (add_left_cancel (show v + 0 = v + v by rwa [add_zero])).symm
  exact ⟨hv.trans ht,ht⟩

lemma delta_norm (t : ℕ) : ‖delta hb S e t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [delta,sub_apply,one_mul,← base_eq,← grad_eq]
  exact (Splice.nonarch _ _).trans (max_le (Splice.stiff (Rank.Tate.norm_extend _) _)
    (Splice.stiff (Rank.Tate.norm_extend _) _))

def chosen (t : ℕ) := Classical.choice (family_contraction hb S e t)
def liftD (t : ℕ) := Rank.Tate.extend (chosen hb S e t).up
def backD (t : ℕ) := Rank.Tate.extend (chosen hb S e t).down

theorem contract (t : ℕ) :
    Splice.Contract ((family hb S e 0).lower (t+1)) (delta hb S e (t+1))
      ((family hb S e 0).lower t) (delta hb S e t) (liftD hb S e t) (backD hb S e t) := by
  rw [← base_eq,← base_eq]
  apply (chosen hb S e t).analytic (delta_norm _ _ _ _) (delta_norm _ _ _ _) (Body.square _ _)
  · intro z
    rw [base_eq,base_eq]
    exact (delta_square hb S e t z).1
  exact fun z => (delta_square hb S e t z).2

def cutoff (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B]
    [LinearOrder (Option B)] (t n : ℕ) := (initial A B t).mask p n

lemma limit_delta (t n : ℕ) :
    (cutoff p A B t n).comp ((delta hb S e t).comp (cutoff p A B (t+1) n)) =
      (delta hb S e t).comp (cutoff p A B (t+1) n) := by
  let G := initial A B (t+1)
  let V := initial A B t
  have he := G.bounded V (A:=baseD hb S e t) (Body.lower _ _) n
  have hg := G.bounded V (A:=gradD hb S e t) (Body.lower _ _) n
  rw [base_eq] at he
  rw [grad_eq] at hg
  rw [delta,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
  exact congrArg₂ (· - ·) he hg

lemma keep_joint {I J : Type} {w : I → PosReal} {v : J → PosReal}
    {D : Arrow p w v} {H : Arrow p v w} {R : Joint.Endo p w} {P : Joint.Endo p v}
    (hd : P.comp (D.comp R) = D.comp R) (hh : R.comp (H.comp P) = H.comp P) :
    P.comp ((D.comp H).comp P) = (D.comp H).comp P := by
  apply ContinuousLinearMap.ext
  intro x
  have he : R (H (P x)) = H (P x) := DFunLike.congr_fun hh x
  have hw : P (D (R (H (P x)))) = D (R (H (P x))) := DFunLike.congr_fun hd _
  rw [he] at hw
  exact hw

open Splice
lemma up_cover (t n : ℕ) :
    (cutoff p A B (t+1) n).comp (((delta hb S e (t+1)).comp (liftD hb S e t)).comp
      (cutoff p A B (t+1) n)) =
    ((delta hb S e (t+1)).comp (liftD hb S e t)).comp (cutoff p A B (t+1) n) :=
  keep_joint (limit_delta hb S e (t+1) n)
    ((initial A B (t+1)).bounded (initial A B (t+2)) (chosen hb S e t).rises.lower n)

lemma down_cover (t n : ℕ) :
    (cutoff p A B t n).comp (((delta hb S e t).comp (backD hb S e t)).comp
      (cutoff p A B t n)) =
    ((delta hb S e t).comp (backD hb S e t)).comp (cutoff p A B t n) :=
  keep_joint (limit_delta hb S e t n)
    ((initial A B t).bounded (initial A B (t+1)) (chosen hb S e t).falls.lower n)

def thread {L : Type} (W : Poles.Window p L) (t : ℕ) :=
  vary W ((family hb S e 0).lower t) (delta hb S e t)

lemma one_gate {L : Type} (W : Poles.Window p L) (t n : ℕ)
    (gi : Poles.Window.BoundedInv
      (gauge W (((delta hb S e (t+1)).comp (liftD hb S e t)).comp (cutoff p A B (t+1) n))) 2)
    (gj : Poles.Window.BoundedInv
      (gauge W (((delta hb S e t).comp (backD hb S e t)).comp (cutoff p A B t n))) 2)
    {x : Sp p (cross W.w (flat (Room A B (t+1))))} (hx : thread hb S e W t x = 0) :
    ∃ z, ‖x - thread hb S e W (t+1) z‖ ≤
      2 * W.r * ‖x - up W (cutoff p A B (t+1) n) x‖ := by
  have he := (initial A B (t+1)).bounded (initial A B t) (A:=baseD hb S e t) (Body.lower _ _) n
  rw [base_eq] at he
  exact (contract hb S e t).vertical
    ⟨Floor.mask_norm _ _ _,Floor.idem _ _ _,up_cover hb S e t n,gi⟩
    ⟨Floor.mask_norm _ _ _,Floor.idem _ _ _,down_cover hb S e t n,gj⟩ he hx

end GpFruit.Stage
end
end

/- Corners -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg
open Poles Joint Poles.Window
variable {p Q : ℕ} [Fact p.Prime] {B I : Type} {w : I → PosReal}

structure Scene (p : ℕ) [Fact p.Prime] where
  labels : Type
  W : Window p labels

def Scene.Covers (F : Scene p) (t : Finset (Bar p)) : Prop :=
  F.W.Separated ∧ ∀ a ∈ t, ∃ b, F.W.z b = teichLift p a

def Available (P : Scene p → Prop) :=
  ∃ t : Finset (Bar p), 0 ∉ t ∧ ∀ᶠ r : ℝ in 𝓝 1, ∀ F, F.W.r = r → F.Covers t → P F

namespace Available

variable {P R : Scene p → Prop}

lemma monotone (h : Available P) (g : ∀ F, P F → R F) : Available R := by
  obtain ⟨t,ht,hq⟩ := h
  refine ⟨t,ht,?_⟩
  filter_upwards [hq] with r hr using fun F he hs => g F (hr F he hs)

lemma joint (h : Available P) (g : Available R) : Available fun F => P F ∧ R F := by
  obtain ⟨t,ht,hq⟩ := h
  obtain ⟨s,hs,hx⟩ := g
  refine ⟨t ∪ s,by simp [ht,hs],?_⟩
  filter_upwards [hq,hx] with r hr hg
  intro F he hf
  exact ⟨hr F he ⟨hf.1, fun a ha => hf.2 a (mem_union_left _ ha)⟩,
    hg F he ⟨hf.1,fun a ha => hf.2 a (mem_union_right _ ha)⟩⟩

lemma all {A : Type} [Fintype A] (P : A → Scene p → Prop) (h : ∀ i, Available (P i)) :
    Available fun F => ∀ i, P i F := by
  choose t ht hr using h
  refine ⟨univ.biUnion t,by simp [ht],?_⟩
  filter_upwards [eventually_all.mpr hr] with r he
  intro F hF hc i
  exact he i F hF ⟨hc.1,fun a ha => hc.2 _ (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩)⟩

lemma near {f : ℝ → Prop} (h : ∀ᶠ r in 𝓝 1, f r) :
    Available fun F : Scene p => f F.W.r := by
  refine ⟨∅,notMem_empty _,?_⟩
  filter_upwards [h] with r hr F he _
  rwa [he]

lemma invert {A : Joint.Endo p w} (h : ‖A‖ ≤ 1)
    (hf : FiniteDimensional ℂ_[p] A.toLinearMap.range) :
    Available fun F : Scene p => BoundedInv (Splice.gauge F.W A) 2 := by
  obtain ⟨l,hn,he⟩ := Roll.kill h hf
  obtain ⟨t,ht,b,_,_,_,hg⟩ := Affinoid.select l.toFinset
    (fun a ha => hn a (List.mem_toFinset.mp ha))
  have hp : ∀ᶠ r : ℝ in 𝓝 1, r^(2*l.length) < 2 :=
    ((continuousAt_id.pow (2*l.length)).tendsto).eventually (gt_mem_nhds (by simp))
  refine ⟨t,ht,?_⟩
  filter_upwards [hg,hp] with r hr hz
  rintro F rfl hs
  have fit (x) (hx : x ∈ l) : F.W.Fits x := by
    rcases hr F.W.large x (List.mem_toFinset.mpr hx) with h|⟨a,ha,hb⟩
    · exact .inl h
    obtain ⟨b,hh⟩ := hs.2 a.val a.property
    exact .inr ⟨b,ha,by rw [hh];exact hb⟩
  obtain ⟨V,hv,h₁,h₂⟩ := Roll.resolvent F.W h he hs.1 fit
  exact ⟨V,hv.trans hz.le,h₁,h₂⟩

end Available

end GammaProg

namespace GpFruit.Stage
open Nuclear.Cube GammaProg GammaProg.Stairs GammaProg.Joint GammaProg.Poles
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder (Option B)]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B) (e : A ≃ Fin d ⊕ Fin l)

def Boundaries (t n : ℕ) (F : Scene p) : Prop :=
  ∀ x : Sp p (cross F.W.w (flat (Room A B (t+1)))), thread hb S e F.W t x = 0 →
    ∃ z, ‖x - thread hb S e F.W (t+1) z‖ ≤
      2*F.W.r*‖x - Splice.up F.W (cutoff p A B (t+1) n) x‖

lemma cut_inv {I J : Type} (G : Floor I)
    {X : Arrow p (flat I) (flat J)} {Y : Arrow p (flat J) (flat I)}
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (n : ℕ) :
    Available fun F : Scene p =>
      Window.BoundedInv (Splice.gauge F.W ((Y.comp X).comp (G.mask p n))) 2 := by
  apply Available.invert _ (G.finite_comp _ _)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_one₀ _ (norm_nonneg _) (G.mask_norm _ _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀ hy (norm_nonneg _) hx)

theorem vertical_free (t n : ℕ) : Available (Boundaries hb S e t n) := by
  have h := contract hb S e t
  have hu := cut_inv (initial A B (t+1)) h.nh h.nC n
  have hv := cut_inv (initial A B t) h.nk h.nA n
  exact (hu.joint hv).monotone fun F hh _ hx => one_gate hb S e F.W t n hh.1 hh.2 hx

end GpFruit.Stage
end
end

end
