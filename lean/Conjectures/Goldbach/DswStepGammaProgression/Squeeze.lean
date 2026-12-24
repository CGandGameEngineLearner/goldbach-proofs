import Conjectures.Goldbach.DswStepGammaProgression.Tags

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
