import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.Coordinates
import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.LocalRings

section
/- Polynomial matrix families through the identity.  Any finite family of lines
   in a submonoid can be combined without prescribing a commutative product. -/
noncomputable section
namespace CPMS.Lower

variable {k : Type} [Field k] {P : Type}

def evM (v : P → k) (F : M (MvPolynomial P k)) : M k :=
  Matrix.of fun i j => MvPolynomial.eval v (F i j)

def derM (t : P) (F : M (MvPolynomial P k)) : M k :=
  Matrix.of fun i j => MvPolynomial.eval (0 : P → k) (MvPolynomial.pderiv t (F i j))

theorem evM_mul (v : P → k) (F H : M (MvPolynomial P k)) :
    evM v (F * H) = evM v F * evM v H := by
  ext i j
  simp only [evM, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]

theorem derM_mul (t : P) (F H : M (MvPolynomial P k)) :
    derM t (F * H) = derM t F * evM 0 H + evM 0 F * derM t H := by
  ext i j
  simp only [derM, evM, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
    map_sum, MvPolynomial.pderiv_mul, map_add, map_mul, Finset.sum_add_distrib]

theorem evM_one (v : P → k) : evM v 1 = 1 := by
  ext i j
  simp [evM, Matrix.one_apply]

theorem derM_one (t : P) : derM t (1 : M (MvPolynomial P k)) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [derM, Matrix.one_apply, h]

def line (t : P) (N : M k) : M (MvPolynomial P k) :=
  Matrix.of fun i j => MvPolynomial.C ((1 : M k) i j) +
    MvPolynomial.X t * MvPolynomial.C (N i j)

theorem evM_line (v : P → k) (t : P) (N : M k) :
    evM v (line t N) = 1 + v t • N := by
  ext i j
  simp [evM, line]

theorem derM_line [DecidableEq P] (s t : P) (N : M k) :
    derM s (line t N) = if s = t then N else 0 := by
  by_cases h : s = t
  · subst t
    ext i j
    simp [derM, line]
  · ext i j
    simp [derM, line, h]

theorem product_lines [DecidableEq P] (S : Submonoid (M k)) (N : P → M k)
    (h : ∀ t : P, ∀ a : k, 1 + a • N t ∈ S) (U : Finset P) :
    ∃ F : M (MvPolynomial P k), evM 0 F = 1 ∧
      (∀ v : P → k, evM v F ∈ S) ∧ ∀ t : P, derM t F = if t ∈ U then N t else 0 := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨1, evM_one _, ?_, ?_⟩
    · intro v
      rw [evM_one]
      exact S.one_mem
    · intro t
      simp only [derM_one, Finset.notMem_empty, ite_false]
  | @insert t V ht ih =>
    obtain ⟨F, hF, hv, hd⟩ := ih
    have hzero : evM 0 (line t (N t)) = 1 := by simp [evM_line]
    refine ⟨line t (N t) * F, ?_, ?_, ?_⟩
    · rw [evM_mul, hzero, hF, one_mul]
    · intro v
      rw [evM_mul, evM_line]
      exact S.mul_mem (h t _) (hv v)
    · intro s
      rw [derM_mul, hzero, hF, mul_one, one_mul, hd, derM_line]
      by_cases hs : s = t
      · subst s
        simp [ht]
      · simp [hs]

theorem integrate_lines [Fintype P] (S : Submonoid (M k)) (N : P → M k)
    (h : ∀ t : P, ∀ a : k, 1 + a • N t ∈ S)
    (hind : LinearIndependent k (fun t => coord (N t))) :
    ∃ F : I × I → MvPolynomial P k,
      (∀ p, MvPolynomial.eval (0 : P → k) (F p) = coord (1 : M k) p) ∧
      (∀ v : P → k, (Matrix.of fun i j => MvPolynomial.eval v (F (i,j))) ∈ S) ∧
      LinearIndependent k (fun t : P => fun p : I × I =>
        MvPolynomial.eval (0 : P → k) (MvPolynomial.pderiv t (F p))) := by
  classical
  obtain ⟨F, hF, hv, hd⟩ := product_lines S N h Finset.univ
  refine ⟨coord F, ?_, hv, ?_⟩
  · intro p
    exact congrArg (fun A : M k => coord A p) hF
  · change LinearIndependent k (fun t : P => coord (derM t F))
    simpa only [hd, Finset.mem_univ, ite_true] using hind

end CPMS.Lower
end
end

section
/- Each pair records the row and column of a visible root entry.
   The last six pairs are chosen to isolate the six diagonal directions. -/
namespace CPMS.Lower

def eligible (r : H) : Prop :=
  levi r ∧ dot r d = 0 ∧ dot r (theta - d) = 0

def offPair : Fin 72 → I × I :=
  ![(1,18),(1,17),(1,16),(1,15),(1,13),(1,12),(1,11),(1,10),(2,8),
    (2,7),(2,6),(3,7),(3,6),(4,6),(2,5),(2,4),(3,5),(3,4),
    (2,3),(4,5),(5,4),(3,2),(4,3),(5,3),(4,2),(5,2),(6,4),
    (6,3),(7,3),(6,2),(7,2),(8,2),(10,1),(11,1),(12,1),(13,1),
    (15,1),(16,1),(17,1),(18,1),(1,9),(2,13),(2,12),(1,8),(2,11),
    (1,7),(1,6),(3,11),(2,10),(1,5),(1,4),(3,10),(1,3),(4,10),
    (5,10),(1,2),(2,1),(10,5),(10,4),(3,1),(10,3),(4,1),(5,1),
    (10,2),(11,3),(6,1),(7,1),(11,2),(8,1),(12,2),(13,2),(9,1)]

def offRoot (j : Fin 72) : H :=
  canonical (offPair j).1 - canonical (offPair j).2

def pin : Fin 6 → I := ![1,2,3,8,15,17]

def fromPin : Fin 6 → I := ![4,7,11,13,16,18]

def pinRoot (j : Fin 6) : H := canonical (pin j) - canonical (fromPin j)

set_option maxHeartbeats 4000000 in
theorem off_eligible : ∀ j : Fin 72, eligible (offRoot j) := by
  unfold eligible levi rt
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem off_injective : Function.Injective offRoot := by
  have h : ∀ i j : Fin 72, offRoot i = offRoot j → i = j := by decide +kernel
  exact fun i j => h i j

set_option maxHeartbeats 1000000 in
theorem pin_eligible : ∀ j : Fin 6, eligible (pinRoot j) ∧ eligible (-pinRoot j) := by
  unfold eligible levi rt
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem pin_dot : ∀ i j : Fin 6,
    dot (pinRoot j) (canonical (pin i)) = if i = j then 4 else 0 := by
  decide +kernel

end CPMS.Lower
end

section
/- Linear coordinates on 56 by 56 matrices.  The tangent in the question uses
   matrices, whereas the affine tangent uses functions on pairs of indices. -/
noncomputable section
namespace CPMS.Translate
open MvPolynomial

variable {k : Type}

def mat (x : I × I → k) : M k := Matrix.of fun i j => x (i,j)

theorem coord_mat (x : I × I → k) : coord (mat x) = x := rfl

theorem mat_coord (g : M k) : mat (coord g) = g := rfl

variable [Field k]

def flatten (k : Type) [Field k] : M k →ₗ[k] (I × I → k) where
  toFun := coord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_injective (k : Type) [Field k] : Function.Injective (flatten k) := by
  intro g h e
  exact congrArg mat e

theorem flatten_tangent (C : Ideal (R k)) :
    (tang k C).map (flatten k) = affineTangent C (coord (1 : M k)) := by
  rw [tang, affineTangent, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hm
  · intro hy
    exact ⟨mat y, hy, rfl⟩

theorem tang_rank (C : Ideal (R k)) :
    Module.finrank k ↥(tang k C) = Module.finrank k ↥(affineTangent C (coord (1 : M k))) := by
  rw [← flatten_tangent]
  exact (Submodule.equivMapOfInjective (flatten k) (flatten_injective k) _).finrank_eq

def left (g : M k) : (I × I → k) →ₗ[k] (I × I → k) where
  toFun x := coord (g * mat x)
  map_add' x y := by
    change coord (g * (mat x + mat y)) = _
    rw [Matrix.mul_add]
    rfl
  map_smul' a x := by
    change coord (g * (a • mat x)) = _
    rw [Matrix.mul_smul]
    rfl

theorem left_coord (g h : M k) : left g (coord h) = coord (g * h) := rfl

theorem left_apply (g : M k) (x : I × I → k) (p : I × I) :
    left g x p = ∑ j, g p.1 j * x (j,p.2) := by
  change (g * mat x) p.1 p.2 = _
  rw [Matrix.mul_apply]
  rfl

theorem left_cancel {g h : M k} (hinv : h * g = 1) (x : I × I → k) :
    left h (left g x) = x := by
  change coord (h * (g * mat x)) = x
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, coord_mat]

theorem left_injective {g h : M k} (hinv : h * g = 1) : Function.Injective (left g) :=
  Function.LeftInverse.injective (left_cancel hinv)

variable {τ : Type}

def family (g : M k) (F : I × I → MvPolynomial τ k) (p : I × I) : MvPolynomial τ k :=
  ∑ j, C (g p.1 j) * F (j,p.2)

theorem ev_family (g : M k) (F : I × I → MvPolynomial τ k) (x : τ → k) :
    (fun p => eval x (family g F p)) = left g (fun p => eval x (F p)) := by
  funext p
  simp only [family, left_apply, map_sum, map_mul, eval_C]

theorem der_family (g : M k) (F : I × I → MvPolynomial τ k) (j : τ) :
    (fun p => eval 0 (pderiv j (family g F p))) =
      left g (fun p => eval 0 (pderiv j (F p))) := by
  funext p
  simp only [family, left_apply, map_sum, pderiv_C_mul, map_mul, eval_C]

theorem independent_family {g h : M k} (hinv : h * g = 1) (F : I × I → MvPolynomial τ k)
    (hi : LinearIndependent k (fun j : τ => fun p => eval 0 (pderiv j (F p)))) :
    LinearIndependent k (fun j : τ => fun p => eval 0 (pderiv j (family g F p))) := by
  have he : (fun j : τ => fun p => eval 0 (pderiv j (family g F p))) =
      (left g) ∘ (fun j : τ => fun p => eval 0 (pderiv j (F p))) := by
    funext j
    exact der_family g F j
  rw [he]
  exact hi.map' _ (LinearMap.ker_eq_bot.mpr (left_injective hinv))

end CPMS.Translate
end
end

section
/- Elementary lines and opposite-root conjugates fixing the distinguished pair. -/
noncomputable section
namespace CPMS.Lower

theorem dot_left (x y z : H) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_right (x y z : H) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_flip (x y : H) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

theorem dot_link {r : H} (hr : eligible r) {i j : I}
    (h : canonical i = canonical j + r) :
    dot r (canonical i) = 4 ∧ dot r (canonical j) = -4 := by
  have hr' : dot r r = 8 := hr.1.1.1
  have hi := (canonical_weight i).1.1
  have hj := (canonical_weight j).1.1
  rw [h, dot_left, dot_right, dot_right, dot_flip (canonical j) r] at hi
  rw [h, dot_right]
  omega

variable (k : Type) [Field k]

def N (r : H) : M k :=
  Matrix.of fun i j => if canonical i = canonical j + r then 1 else 0

theorem N_entry (r : H) (i j : I) :
    N k r i j = if canonical i = canonical j + r then 1 else 0 := rfl

theorem N_diag {r : H} (hr : eligible r) (i : I) : N k r i i = 0 := by
  rw [N_entry, ite_eq_right]
  intro h
  have := dot_link hr h
  omega

theorem N_square {r : H} (hr : eligible r) : N k r * N k r = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [N_entry, N_entry]
  split_ifs with a b
  · have h₁ := (dot_link hr a).2
    have h₂ := (dot_link hr b).1
    omega
  all_goals simp

theorem N_fixes {r : H} (hr : eligible r) :
    (N k r).mulVec (w k canonical) = 0 := by
  funext i
  change (∑ j : I, N k r i j * w k canonical j) = 0
  apply Finset.sum_eq_zero
  intro j _
  rw [N_entry]
  split_ifs with h
  · have hn := (dot_link hr h).2
    have hw : ¬ (canonical j = d ∨ canonical j = theta - d) := by
      rintro (hd | hd)
      · rw [hd, hr.2.1] at hn
        contradiction
      · rw [hd, hr.2.2] at hn
        contradiction
    simp [w, hw]
  · exact zero_mul _

def fixed : Submonoid (M k) where
  carrier := {g | g ∈ G k canonical ∧ g.mulVec (w k canonical) = w k canonical}
  one_mem' := ⟨(G k canonical).one_mem, Matrix.one_mulVec _⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨(G k canonical).mul_mem ha.1 hb.1, ?_⟩
    rw [← Matrix.mulVec_mulVec, hb.2, ha.2]

theorem N_line {r : H} (hr : eligible r) (t : k) : 1 + t • N k r ∈ fixed k := by
  constructor
  · apply Submonoid.subset_closure
    refine ⟨r, hr.1, t, ?_⟩
    ext i j
    simp [X, N, mul_ite]
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, N_fixes k hr,
      smul_zero, add_zero]

def conjugate (r : H) : M k :=
  (1 + N k (-r)) * N k r * (1 + N k (-r))

variable [CharP k 2]

theorem square_line {r : H} (hr : eligible r) :
    (1 + N k r) * (1 + N k r) = 1 := by
  have htwo : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have hs : N k r + N k r = 0 := by
    rw [← two_smul k, htwo, zero_smul]
  rw [add_mul, one_mul, mul_add, mul_one, N_square k hr, add_zero, add_assoc, hs, add_zero]

theorem conjugate_line {r : H} (hr : eligible r) (hm : eligible (-r)) (t : k) :
    1 + t • conjugate k r ∈ fixed k := by
  have hU : 1 + N k (-r) ∈ fixed k := by simpa using N_line k hm 1
  have h := (fixed k).mul_mem ((fixed k).mul_mem hU (N_line k hr t)) hU
  rw [mul_add (1 + N k (-r)) 1 (t • N k r), mul_one, add_mul, square_line k hm,
    mul_smul_comm, smul_mul_assoc] at h
  exact h

end CPMS.Lower
end
end

section
/- Six diagonal tests followed by 72 off-diagonal tests give a triangular
   coordinate minor with unit diagonal.  No sign or division is needed. -/
noncomputable section
namespace CPMS.Lower

variable (k : Type) [Field k]

theorem off_entry (i j : Fin 72) :
    coord (N k (offRoot j)) (offPair i) = if i = j then 1 else 0 := by
  have h : canonical (offPair i).1 = canonical (offPair i).2 + offRoot j ↔ i = j := by
    rw [add_comm, ← sub_eq_iff_eq_add]
    exact off_injective.eq_iff
  simp only [coord, N_entry, h]

theorem pin_back_zero (i j : Fin 6) (t : I) :
    N k (-pinRoot j) (pin i) t = 0 := by
  rw [N_entry, ite_eq_right]
  intro h
  have hneg : dot (-pinRoot j) (canonical (pin i)) =
      -dot (pinRoot j) (canonical (pin i)) := by
    simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hn := (dot_link (pin_eligible j).2 h).1
  rw [hneg, pin_dot] at hn
  split at hn <;> contradiction

theorem pin_return (i : Fin 6) :
    (N k (pinRoot i) * N k (-pinRoot i)) (pin i) (pin i) = 1 := by
  have h : canonical (pin i) = canonical (fromPin i) + pinRoot i := by
    unfold pinRoot
    rw [add_comm, sub_add_cancel]
  have h' : canonical (fromPin i) = canonical (pin i) + -pinRoot i := by
    rw [h, add_assoc, add_neg_cancel, add_zero]
  rw [Matrix.mul_apply, Finset.sum_eq_single (fromPin i)]
  · rw [N_entry, N_entry, ite_eq_left h, ite_eq_left h', one_mul]
  · intro t _ ht
    have hx : canonical (pin i) ≠ canonical t + pinRoot i := by
      intro he
      apply ht
      exact canonical_injective (add_right_cancel (he.symm.trans h))
    rw [N_entry, ite_eq_right hx, zero_mul]
  · simp

theorem pin_entry (i j : Fin 6) :
    conjugate k (pinRoot j) (pin i) (pin i) = if i = j then 1 else 0 := by
  have hz (A : M k) : (N k (-pinRoot j) * A) (pin i) (pin i) = 0 := by
    rw [Matrix.mul_apply]
    simp [pin_back_zero]
  rw [conjugate, Matrix.mul_assoc, add_mul, one_mul, Matrix.add_apply,
    hz, add_zero, mul_add, mul_one, Matrix.add_apply, N_diag k (pin_eligible j).1, zero_add]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, pin_return]
  · rw [ite_eq_right h, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    have hx : canonical (pin i) ≠ canonical t + pinRoot j := by
      intro he
      have hh := (dot_link (pin_eligible j).1 he).1
      rw [pin_dot, ite_eq_right h] at hh
      contradiction
    rw [N_entry, ite_eq_right hx, zero_mul]

def directions : Fin 72 ⊕ Fin 6 → M k :=
  Sum.elim (fun i => N k (offRoot i)) (fun j => conjugate k (pinRoot j))

theorem independent :
    LinearIndependent k (fun i => coord (directions k i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hv (p : I × I) :
      (∑ i : Fin 72, c (.inl i) * coord (N k (offRoot i)) p) +
        (∑ j : Fin 6, c (.inr j) * coord (conjugate k (pinRoot j)) p) = 0 := by
    have h := congrFun hc p
    rw [Finset.sum_apply, Fintype.sum_sum_type] at h
    exact h
  have hdiag (i : Fin 6) : c (.inr i) = 0 := by
    have h := hv (pin i, pin i)
    have hn (j : Fin 72) : N k (offRoot j) (pin i) (pin i) = 0 :=
      N_diag k (off_eligible j) _
    simpa [coord, hn, pin_entry] using h
  intro t
  cases t with
  | inr i => exact hdiag i
  | inl i => simpa [hdiag, off_entry] using hv (offPair i)

end CPMS.Lower
end
end

section
noncomputable section
namespace CPMS

open Lower

/-- A 78-parameter polynomial family inside the point stabilizer.  The
    derivatives of its coordinate functions have full column rank at zero. -/
theorem lower_family (k : Type) [Field k] [CharP k 2] :
    ∃ F : I × I → MvPolynomial (Fin 78) k,
      (∀ p, MvPolynomial.eval (0 : Fin 78 → k) (F p) = coord (1 : M k) p) ∧
      (∀ v : Fin 78 → k,
        let g : M k := Matrix.of fun i j => MvPolynomial.eval v (F (i,j))
        g ∈ G k canonical ∧ g.mulVec (w k canonical) = w k canonical) ∧
      LinearIndependent k (fun i : Fin 78 => fun p : I × I =>
        MvPolynomial.eval (0 : Fin 78 → k) (MvPolynomial.pderiv i (F p))) := by
  let e : Fin 78 ≃ Fin 72 ⊕ Fin 6 :=
    (finSumFinEquiv : Fin 72 ⊕ Fin 6 ≃ Fin (72 + 6)).symm
  have hmem : ∀ j : Fin 72 ⊕ Fin 6, ∀ t : k, 1 + t • directions k j ∈ fixed k := by
    rintro (i | j) t
    · exact N_line k (off_eligible i) t
    · exact conjugate_line k (pin_eligible j).1 (pin_eligible j).2 t
  exact integrate_lines (fixed k) (fun i => directions k (e i))
    (fun i => hmem (e i)) ((independent k).comp e e.injective)

end CPMS
end
end

section
noncomputable section
namespace CPMS
open MvPolynomial
variable {k : Type} [Field k]

theorem affinePoint_sup_range {σ ι : Type} (C : Ideal (MvPolynomial σ k))
    (F : ι → MvPolynomial σ k) (v : σ → k) :
    affinePoint (C ⊔ Ideal.span (Set.range F)) v ↔
      affinePoint C v ∧ ∀ i, eval v (F i) = 0 := by
  have eq : ∀ C : Ideal (MvPolynomial σ k), affinePoint C v ↔ C ≤ RingHom.ker (eval v) :=
    fun _ => Iff.rfl
  rw [eq, eq, sup_le_iff, Ideal.span_le]
  simp [Set.range_subset_iff, RingHom.mem_ker]

theorem eval_u (g : M k) (a : I → H) (i : I) :
    eval (coord g) (u k a i) = g.mulVec (w k a) i := by
  simp only [u, map_sum, map_mul, eval_X, eval_C, coord]
  rfl

theorem point_A_iff (g : M k) :
    affinePoint (A k canonical) (coord g) ↔
      affinePoint (J k canonical) (coord g) ∧ g.mulVec (w k canonical) = w k canonical := by
  rw [A, affinePoint_sup_range]
  simp only [map_sub, eval_C, eval_u, sub_eq_zero, funext_iff]

theorem point_J_of_mem {g : M k} (hg : g ∈ G k canonical) :
    affinePoint (J k canonical) (coord g) :=
  fun _ hf => mem_J.mp hf g hg

theorem eval_J_comp {g : M k} (hg : affinePoint (J k canonical) (coord g))
    (F : M (R k)) {f : R k}
    (h : ∀ b ∈ G k canonical, eval (coord (EMat b F)) f = 0) :
    eval (coord (EMat g F)) f = 0 := by
  rw [← hm_eval_comp]
  apply hg
  apply mem_J.mpr
  intro b hb
  rw [hm_eval_comp]
  exact h b hb

theorem point_J_mul {g h : M k} (hg : affinePoint (J k canonical) (coord g))
    (hh : affinePoint (J k canonical) (coord h)) :
    affinePoint (J k canonical) (coord (g*h)) := by
  intro f hf
  have h₁ (g' : M k) (hg' : g' ∈ G k canonical) : eval (coord (g' * h)) f = 0 := by
    have h' := eval_J_comp hh (matC g' * (P : M (R k))) (f := f) (by
      intro b hb
      rw [EMat_mul, EMat_P, EMat_matC]
      exact mem_J.mp hf _ (mul_mem hg' hb))
    rwa [EMat_mul, EMat_P, EMat_matC] at h'
  have h₂ := eval_J_comp hg ((P : M (R k)) * matC h) (f := f) (by
    intro b hb
    rw [EMat_mul, EMat_P, EMat_matC]
    exact h₁ b hb)
  rwa [EMat_mul, EMat_P, EMat_matC] at h₂

theorem point_J_adj {g : M k} (hg : affinePoint (J k canonical) (coord g)) :
    affinePoint (J k canonical) (coord (adj g)) := by
  intro f hf
  have he := eval_J_comp hg (adj (P : M (R k))) (f := f) (by
    intro b hb
    rw [EMat_adj, EMat_P]
    exact mem_J.mp hf _ (adj_mem hb))
  rwa [EMat_adj, EMat_P] at he

variable [CharP k 2]

theorem point_mul_adj {g : M k} (hg : affinePoint (J k canonical) (coord g)) :
    g * adj g = 1 := by
  ext i j
  have he := hg _ (paired_identity_poly i j)
  rw [map_sub, eval_C, sub_eq_zero] at he
  change EMat g ((P : M (R k)) * adj (P : M (R k))) i j = _ at he
  rwa [EMat_mul, EMat_adj, EMat_P] at he

theorem point_adj_mul {g : M k} (hg : affinePoint (J k canonical) (coord g)) :
    adj g * g = 1 := by
  simpa only [adj_adj] using point_mul_adj (point_J_adj hg)

end CPMS
end
end

section
/- Coordinate pullback by left multiplication.  All statements are scheme-level:
   to transfer tangents we ask that the ideal itself be preserved. -/
noncomputable section
namespace CPMS.Translate
open MvPolynomial

variable {k : Type} [Field k]

def pull (g : M k) : R k →ₐ[k] R k :=
  aeval (coord (matC g * P))

theorem pull_C (g : M k) (a : k) : pull g (C a) = C a := by
  rw [pull, aeval_C, MvPolynomial.algebraMap_eq]

theorem pull_X (g : M k) (p : I × I) :
    pull g (MvPolynomial.X p) = coord (matC g * P) p := by
  rw [pull, aeval_X]

theorem ev_pull (g : M k) (x : I × I → k) (f : R k) :
    eval x (pull g f) = eval (left g x) f := by
  change eval (coord (mat x)) (aeval (coord (matC g * P)) f) = eval (coord (g * mat x)) f
  rw [hm_eval_comp, EMat_mul, EMat_matC, EMat_P]

theorem dir_sum (x y : I × I → k) (f : I → R k) :
    affineDir x y (∑ j, f j) = ∑ j, affineDir x y (f j) := by
  simp only [affineDir, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem dir_variable (g : M k) (x y : I × I → k) (p : I × I) :
    affineDir x y (coord (matC g * P) p) = left g y p := by
  rw [coord, Matrix.mul_apply, dir_sum, left_apply]
  simp only [matC, P, Matrix.of_apply, affineDir_mul, affineDir_C, affineDir_X, mul_zero,
    zero_add, eval_C]

theorem dir_pull (g : M k) (x y : I × I → k) (f : R k) :
    affineDir x y (pull g f) = affineDir (left g x) (left g y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [pull_C, affineDir_C, affineDir_C]
  | add f h hf hh => rw [map_add, affineDir_add, hf, hh, affineDir_add]
  | mul_X f p hf =>
    rw [map_mul, affineDir_mul, ev_pull, ev_pull, hf, pull_X, dir_variable,
      affineDir_mul, affineDir_X]

theorem tangent_map (g : M k) {C : Ideal (R k)}
    (hs : ∀ f ∈ C, pull g f ∈ C) (x : I × I → k) :
    (affineTangent C x).map (left g) ≤ affineTangent C (left g x) := by
  rw [affineTangent, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, hy, rfl⟩
  apply Submodule.subset_span
  intro f hf
  change affineDir (left g x) (left g y) f = 0
  rw [← dir_pull]
  exact hy _ (hs f hf)

theorem tangent_rank_le {g h : M k} (hinv : h * g = 1) {C : Ideal (R k)}
    (hs : ∀ f ∈ C, pull g f ∈ C) (x : I × I → k) :
    Module.finrank k ↥(affineTangent C x) ≤ Module.finrank k ↥(affineTangent C (left g x)) := by
  have he := (Submodule.equivMapOfInjective (left g) (left_injective hinv)
    (affineTangent C x)).finrank_eq
  exact he.le.trans (Submodule.finrank_mono (tangent_map g hs x))

theorem pull_u (g : M k) (i : I) :
    pull g (u k canonical i) = ∑ j, C (g i j) * u k canonical j := by
  simp only [u, map_sum, map_mul, pull_X, pull_C, coord, Matrix.mul_apply, matC, P,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem pull_fixed (g : M k) (hw : g.mulVec (w k canonical) = w k canonical) (i : I) :
    pull g (u k canonical i - C (w k canonical i)) =
      ∑ j, C (g i j) * (u k canonical j - C (w k canonical j)) := by
  have h : ∑ j, g i j * w k canonical j = w k canonical i := congrFun hw i
  rw [map_sub, pull_u, pull_C]
  simp only [mul_sub, Finset.sum_sub_distrib, ← map_mul, ← map_sum, h]

/-- Preservation of J and the fixed-vector equation imply preservation of A.
    This step does not use radicality of A. -/
theorem pull_A {g : M k} (hJ : ∀ f ∈ J k canonical, pull g f ∈ J k canonical)
    (hw : g.mulVec (w k canonical) = w k canonical) :
    ∀ f ∈ A k canonical, pull g f ∈ A k canonical := by
  have hle : A k canonical ≤ Ideal.comap (pull g) (A k canonical) := by
    refine sup_le ?_ (Ideal.span_le.mpr ?_)
    · intro f hf
      exact (le_sup_left : J k canonical ≤ A k canonical) (hJ f hf)
    · rintro _ ⟨i, rfl⟩
      change pull g (u k canonical i - C (w k canonical i)) ∈ A k canonical
      rw [pull_fixed g hw]
      apply Ideal.sum_mem
      intro j _
      apply Ideal.mul_mem_left
      exact (le_sup_right : Ideal.span (Set.range fun i =>
        u k canonical i - C (w k canonical i)) ≤ A k canonical)
        (Ideal.subset_span ⟨j, rfl⟩)
  exact fun _ hf => hle hf

end CPMS.Translate
end
end

section
/- Translation acts on the defining equations and transports the polynomial
   family at the identity to every affine point of the fixed-vector locus. -/
noncomputable section
namespace CPMS.Translate
open MvPolynomial

variable {k : Type} [Field k]

theorem one_point (k : Type) [Field k] : affinePoint (A k canonical) (coord (1 : M k)) := by
  apply (point_A_iff _).mpr
  exact ⟨point_J_of_mem (G k canonical).one_mem, Matrix.one_mulVec _⟩

theorem point_preserves {g : M k} (hg : affinePoint (A k canonical) (coord g)) :
    ∀ f ∈ A k canonical, pull g f ∈ A k canonical := by
  obtain ⟨hj, hw⟩ := (point_A_iff g).mp hg
  refine pull_A ?_ hw
  intro f hf
  apply mem_J.mpr
  intro a ha
  rw [ev_pull, left_coord]
  exact point_J_mul hj (point_J_of_mem ha) f hf

theorem left_point {g : M k} (hg : affinePoint (A k canonical) (coord g))
    {x : I × I → k} (hx : affinePoint (A k canonical) x) :
    affinePoint (A k canonical) (left g x) := by
  intro f hf
  rw [← ev_pull]
  exact hx _ (point_preserves hg f hf)

theorem left_tangent {g : M k} (hg : affinePoint (A k canonical) (coord g))
    (x : I × I → k) :
    (affineTangent (A k canonical) x).map (left g) ≤
      affineTangent (A k canonical) (left g x) :=
  tangent_map g (point_preserves hg) x

def param78 (D : Ideal (R k)) (p : I × I → k) : Prop :=
  ∃ F : I × I → MvPolynomial (Fin 78) k,
    (∀ i, eval 0 (F i) = p i) ∧
    (∀ x : Fin 78 → k, affinePoint D (fun i => eval x (F i))) ∧
    LinearIndependent k (fun j : Fin 78 => fun i => eval 0 (pderiv j (F i)))

variable [CharP k 2]

theorem adj_point {g : M k} (hg : affinePoint (A k canonical) (coord g)) :
    affinePoint (A k canonical) (coord (adj g)) := by
  obtain ⟨hj, hw⟩ := (point_A_iff g).mp hg
  refine (point_A_iff _).mpr ⟨point_J_adj hj, ?_⟩
  calc
    (adj g).mulVec (w k canonical) = (adj g).mulVec (g.mulVec (w k canonical)) :=
      congrArg _ hw.symm
    _ = w k canonical := by rw [Matrix.mulVec_mulVec, point_adj_mul hj, Matrix.one_mulVec]

theorem left_tangent_eq {g : M k} (hg : affinePoint (A k canonical) (coord g))
    (x : I × I → k) :
    (affineTangent (A k canonical) x).map (left g) =
      affineTangent (A k canonical) (left g x) := by
  apply le_antisymm (left_tangent hg x)
  intro y hy
  have hj := ((point_A_iff g).mp hg).1
  have hz := left_tangent (adj_point hg) (left g x)
  rw [left_cancel (point_adj_mul hj)] at hz
  exact ⟨left (adj g) y, hz ⟨y, hy, rfl⟩, left_cancel (point_mul_adj hj) y⟩

theorem rank_at_point (x : I × I → k) (hx : affinePoint (A k canonical) x) :
    Module.finrank k ↥(affineTangent (A k canonical) x) =
      Module.finrank k ↥(tang k (A k canonical)) := by
  let g := mat x
  have hg : affinePoint (A k canonical) (coord g) := hx
  have hj := ((point_A_iff g).mp hg).1
  have he := (Submodule.equivMapOfInjective (left g)
    (left_injective (point_adj_mul hj))
    (affineTangent (A k canonical) (coord (1 : M k)))).finrank_eq
  rw [left_tangent_eq hg, left_coord, Matrix.mul_one] at he
  rw [tang_rank]
  exact he.symm

theorem one_family (k : Type) [Field k] [CharP k 2] :
    param78 (A k canonical) (coord (1 : M k)) := by
  obtain ⟨F, hzero, hmem, hind⟩ := lower_family k
  refine ⟨F, hzero, ?_, hind⟩
  intro x
  let g : M k := Matrix.of fun i j => eval x (F (i,j))
  change affinePoint (A k canonical) (coord g)
  exact (point_A_iff g).mpr ⟨point_J_of_mem (hmem x).1, (hmem x).2⟩

theorem family_at_point (p : I × I → k) (hp : affinePoint (A k canonical) p) :
    param78 (A k canonical) p := by
  let g := mat p
  have hg : affinePoint (A k canonical) (coord g) := hp
  obtain ⟨F, hzero, hpt, hi⟩ := one_family k
  refine ⟨family g F, ?_, ?_, independent_family
    (point_adj_mul ((point_A_iff g).mp hg).1) F hi⟩
  · have hz := ev_family g F 0
    rw [funext hzero, left_coord, Matrix.mul_one] at hz
    exact congrFun hz
  · intro x
    rw [ev_family]
    exact left_point hg (hpt x)

theorem tang_lower (k : Type) [Field k] [CharP k 2] [Infinite k] :
    78 ≤ Module.finrank k ↥(tang k (A k canonical)) := by
  obtain ⟨F, hzero, hpt, hi⟩ := one_family k
  rw [tang_rank]
  simpa only [Fintype.card_fin] using affineTangent_lower F hzero hpt hi

end CPMS.Translate
end
end

section
namespace CPMS

theorem translated_result (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
    (hu : Module.finrank k ↥(tang k (A k canonical)) ≤ 78) :
    (A k canonical).IsRadical ∧
      ringKrullDim (R k ⧸ A k canonical) = (↑(78 : ENat) : WithBot ENat) ∧
      Module.finrank k ↥(tang k (A k canonical)) = 78 := by
  have hbound : ∀ p, affinePoint (A k canonical) p →
      Module.finrank k ↥(affineTangent (A k canonical) p) ≤ Fintype.card (Fin 78) := by
    intro p hp
    rw [Translate.rank_at_point p hp, Fintype.card_fin]
    exact hu
  have h := smooth_param (τ := Fin 78) (A k canonical)
    ⟨coord (1 : M k), Translate.one_point k⟩ hbound Translate.family_at_point
  rw [Fintype.card_fin] at h
  exact ⟨h.1, h.2, le_antisymm hu (Translate.tang_lower k)⟩

end CPMS
end
