import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.Coordinates
import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.Curves
import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.Upper

section
/- The infinitesimal element 1 + ε of the scalar group of square roots of
   unity supplies a tangent of the line stabilizer. Its action at the
   distinguished pair separates it from the vector stabilizer. -/
noncomputable section
namespace CPMS

open MvPolynomial TrivSqZeroExt

variable {k : Type} [Field k]

lemma dual_eval_D {g : M (DualNumber k)} {Y : M k}
    (h₀ : ∀ p, fst (coord g p) = coord (1 : M k) p)
    (h₁ : ∀ p, snd (coord g p) = coord Y p) (f : R k) :
    fst (eval₂Hom (algebraMap k (DualNumber k)) (coord g) f) = eval (coord (1 : M k)) f ∧
    snd (eval₂Hom (algebraMap k (DualNumber k)) (coord g) f) = D Y f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [eval₂Hom_C, eval_C, D_C]
    exact ⟨rfl, rfl⟩
  | add f u hf hu =>
    rw [map_add, fst_add, snd_add, map_add, D_add, hf.1, hf.2, hu.1, hu.2]
    exact ⟨rfl, rfl⟩
  | mul_X f i hf =>
    rw [map_mul, fst_mul, DualNumber.snd_mul, map_mul, D_mul, eval₂Hom_X', eval_X,
      D_X, hf.1, hf.2, h₀, h₁]
    exact ⟨rfl, add_comm _ _⟩

lemma dual_pt_tang {g : M (DualNumber k)} {Y : M k} {C : Ideal (R k)}
    (h₀ : ∀ p, fst (coord g p) = coord (1 : M k) p)
    (h₁ : ∀ p, snd (coord g p) = coord Y p)
    (h : pt k C g) : Y ∈ tang k C := by
  apply mem_tang
  intro f hf
  rw [← (dual_eval_D h₀ h₁ f).2, h f hf, snd_zero]

theorem torus_tangent [CharP k 2] {r : H} (hr : levi r) (hd : dot r d = 4)
    (hpt : ∀ (S : Type) [CommRing S] [Algebra k S], ∀ z : S, z^2 = 1 →
      pt k (B k canonical) (tor canonical r z)) :
    let Y : M k := Matrix.diagonal (fun i => if dot r (canonical i) = 0 then 0 else 1)
    Y ∈ tang k (B k canonical) ∧ Y ∉ tang k (A k canonical) ∧ Y * Y = Y := by
  intro Y
  refine ⟨?_, ?_, ?_⟩
  · let z : DualNumber k := 1 + DualNumber.eps
    have hz : z ^ 2 = 1 := by
      rw [pow_two]
      apply TrivSqZeroExt.ext
      · simp [z]
      · rw [DualNumber.snd_mul]
        simp [z, CharTwo.add_self_eq_zero]
    refine dual_pt_tang ?_ ?_ (hpt (DualNumber k) z hz)
    · rintro ⟨i,j⟩
      by_cases h : i = j
      · subst j
        simp only [coord, tor, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split <;> simp [z]
      · simp [coord, tor, h]
    · rintro ⟨i,j⟩
      by_cases h : i = j
      · subst j
        simp only [coord, tor, Y, Matrix.diagonal_apply_eq]
        split <;> simp [z]
      · simp [coord, tor, Y, Matrix.diagonal_apply_ne _ h]
  · intro h
    have he := Yw_of_mem_tang h 55
    have hh : dot r (canonical 55) = -4 := by
      rw [show (55 : I) = (0 : I).rev from rfl, dot_rev hr, canonical_d, hd]
    norm_num [Y, Matrix.diagonal_apply_ne _ (show (55 : I) ≠ 0 by decide), hh] at he
  · dsimp only [Y]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

end CPMS
end
end

section
noncomputable section
namespace CPMS

variable {S : Type} [CommRing S]

def sh (r : H) (s : S) : M S :=
  Matrix.of fun i j => if canonical i = canonical j + r then s else 0

def qform (v : I → S) : S := ∑ i : I, if i < i.rev then v i * v i.rev else 0

theorem qform_add (v u : I → S) :
    qform (v + u) = qform v + qform u + (∑ i, u i * v i.rev) := by
  let T (i : I) := if i < i.rev then u i * v i.rev else 0
  let W (i : I) := if i < i.rev then v i * u i.rev else 0
  have hcross : ∑ i, u i * v i.rev = ∑ i, T i + ∑ i, W i := by
    rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm I) W, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change u i * v i.rev = T i + W i.rev
    have hne : i ≠ i.rev := by
      intro hh
      have ht := congrArg Fin.val hh
      rw [Fin.val_rev] at ht
      omega
    rcases lt_or_gt_of_ne hne with h|h
    · simp [T, W, h, h.not_gt]
    · simp [T, W, h, h.not_gt, mul_comm]
  rw [hcross]
  simp only [qform, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [T, W, Pi.add_apply]
  by_cases hi : i < i.rev <;> simp only [hi, ite_true, ite_false] <;> ring

theorem sh_vanish {r : H} (hr : levi r) (s : S) (v : I → S)
    {i : I} (hi : dot r (canonical i) ≠ 4) : (sh r s).mulVec v i = 0 := by
  change (∑ j : I, sh r s i j * v j) = 0
  apply Finset.sum_eq_zero
  intro j _
  have h : canonical i ≠ canonical j + r := fun he => hi (shifted_dot hr he).1
  simp [sh, h]

theorem sh_no_mate {r : H} (hr : levi r) (i : I) :
    canonical i ≠ canonical i.rev + r := by
  intro he
  have h : levi (canonical i - canonical i.rev) := by rw [he,add_sub_cancel_left]; exact hr
  have hn := (levi_sub_iff _ _).mp h
  have ht : dot (canonical i) theta = 4 := by
    have := (canonical_weight i).2
    norm_num [dot,theta,Fin.sum_univ_succ]
    omega
  rw [canonical_rev, dot_sub, ht, (canonical_weight i).1.1] at hn
  omega

theorem qform_sh {r : H} (hr : levi r) (s : S) (v : I → S) :
    qform ((sh r s).mulVec v) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : dot r (canonical i) = 4
  · have h' : dot r (canonical i.rev) ≠ 4 := by rw [dot_rev hr, h]; decide
    simp [sh_vanish hr s v h']
  · simp [sh_vanish hr s v h]

set_option maxRecDepth 8000 in
theorem sh_cross [CharP S 2] {r : H} (hr : levi r) (s : S) (v : I → S) :
    (∑ i : I, (sh r s).mulVec v i * v i.rev) = 0 := by
  let f : I × I → S := fun p => sh r s p.1 p.2 * v p.2 * v p.1.rev
  change (∑ i : I, (∑ j : I, sh r s i j * v j) * v i.rev) = 0
  simp only [Finset.sum_mul]
  rw [← Fintype.sum_prod_type f]
  refine Finset.sum_ninvolution (fun p => (p.2.rev,p.1.rev)) ?_ ?_
    (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i,j⟩
    apply CharTwo.add_eq_zero.mpr
    simp only [f, sh, Matrix.of_apply, Fin.rev_rev, shifted_rev]
    ring
  · rintro ⟨i,j⟩ hn he
    have he' : j.rev = i := congrArg Prod.fst he
    have hj : j = i.rev := Fin.rev_eq_iff.mp he'
    exact hn (by simp [f, sh, hj, sh_no_mate hr i])
  · intro p
    simp

theorem qform_action [CharP S 2] {r : H} (hr : levi r) (s : S) (v : I → S) :
    qform ((1 + sh r s).mulVec v) = qform v := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, qform_add, qform_sh hr, sh_cross hr, add_zero, add_zero]

variable {k : Type} [Field k]

theorem qform_G [CharP k 2] {g : M k} (hg : g ∈ G k canonical) (v : I → k) :
    qform (g.mulVec v) = qform v := by
  induction hg using Submonoid.closure_induction generalizing v with
  | one => rw [Matrix.one_mulVec]
  | mem x hx =>
    obtain ⟨r,hr,s,rfl⟩ := hx
    exact qform_action hr s v
  | mul g h _ _ hg hh =>
    rw [← Matrix.mulVec_mulVec, hg, hh]

theorem qform_w (k : Type) [Field k] : qform (w k canonical) = 1 := by
  unfold qform
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left (by decide), w_val, w_val]
    norm_num
  · intro i _ hi
    by_cases ht : i = 55
    · subst i
      rw [ite_eq_right (by decide)]
    · rw [w_val, ite_eq_right (show ¬(i = 0 ∨ i = 55) by simp [hi,ht])]
      simp
  · simp

theorem qform_mem [CharP k 2] :
    qform (u k canonical) - 1 ∈ J k canonical := by
  apply mem_J.mpr
  intro g hg
  rw [map_sub, map_one, sub_eq_zero]
  have hv := (qform_G hg (w k canonical)).trans (qform_w k)
  simpa only [qform, map_sum, apply_ite (MvPolynomial.eval (coord g)),
    map_mul, eval_u, map_zero] using hv

end CPMS
end
end

section
noncomputable section
namespace CPMS
open MvPolynomial
variable {k S : Type} [Field k] [CommRing S]

def bw (S : Type) [CommRing S] (i : I) : S := if i = 0 ∨ i = 55 then 1 else 0

theorem bw_zero (S : Type) [CommRing S] : bw S 0 = 1 := by simp [bw]

theorem bw_eq (k : Type) [Field k] : bw k = w k canonical := by
  funext i
  exact (w_val k i).symm

theorem qform_bw (S : Type) [CommRing S] : qform (bw S) = 1 := by
  unfold qform
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left (by decide), bw_zero, show (0 : I).rev = 55 by decide]
    simp [bw]
  · intro i _ hi
    by_cases ht : i = 55
    · subst i
      rw [ite_eq_right (by decide)]
    · rw [show bw S i = 0 by simp [bw,hi,ht]]
      simp
  · simp

theorem qform_smul (s : S) (v : I → S) : qform (s • v) = s^2 * qform v := by
  unfold qform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  split <;> ring

variable [Algebra k S]

theorem map_w (k S : Type) [Field k] [CommRing S] [Algebra k S] (i : I) :
    algebraMap k S (w k canonical i) = bw S i := by
  rw [w_val, bw, apply_ite (algebraMap k S), map_one, map_zero]

theorem eval₂_u (k : Type) [Field k] [Algebra k S] (g : M S) (i : I) :
    eval₂Hom (algebraMap k S) (coord g) (u k canonical i) = g.mulVec (bw S) i := by
  simp only [u, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C, coord, map_w]
  rfl

theorem pt_sup_range {ι : Type} (C : Ideal (R k)) (F : ι → R k) (g : M S) :
    pt k (C ⊔ Ideal.span (Set.range F)) g ↔
      pt k C g ∧ ∀ i, eval₂Hom (algebraMap k S) (coord g) (F i) = 0 := by
  have eq : ∀ U : Ideal (R k), pt k U g ↔ U ≤ RingHom.ker (eval₂Hom (algebraMap k S) (coord g)) :=
    fun _ => Iff.rfl
  rw [eq, eq, sup_le_iff, Ideal.span_le]
  simp [Set.range_subset_iff, RingHom.mem_ker]

theorem pt_A_ring (k : Type) [Field k] [Algebra k S] (g : M S) :
    pt k (A k canonical) g ↔ pt k (J k canonical) g ∧ g.mulVec (bw S) = bw S := by
  rw [A, pt_sup_range]
  simp only [map_sub, eval₂Hom_C, eval₂_u, map_w, sub_eq_zero, funext_iff]

theorem pt_B_ring (k : Type) [Field k] [Algebra k S] (g : M S) :
    pt k (B k canonical) g ↔ pt k (J k canonical) g ∧
      ∃ z : S, g.mulVec (bw S) = z • bw S := by
  rw [B, pt_sup_range]
  simp only [map_sub, map_mul, eval₂Hom_C, eval₂_u, map_w, sub_eq_zero]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨g.mulVec (bw S) 0, ?_⟩
    funext i
    simpa only [bw_zero, mul_one, Pi.smul_apply, smul_eq_mul] using h (i,0)
  · rintro ⟨z,hz⟩ ⟨i,j⟩
    rw [hz]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem scale_eq {z t : S} (h : z • bw S = t • bw S) : z = t := by
  simpa only [Pi.smul_apply, smul_eq_mul, bw_zero, mul_one] using congrFun h 0

theorem preserves_qform [CharP k 2] {g : M S} (hg : pt k (J k canonical) g) :
    qform (g.mulVec (bw S)) = 1 := by
  have hh := hg _ qform_mem
  rw [map_sub, map_one, sub_eq_zero] at hh
  simpa only [qform, map_sum, apply_ite (eval₂Hom (algebraMap k S) (coord g)),
    map_mul, eval₂_u, map_zero] using hh

theorem scale_sq [CharP k 2] {g : M S} (hg : pt k (J k canonical) g)
    {z : S} (hz : g.mulVec (bw S) = z • bw S) : z ^ 2 = 1 := by
  have hq := preserves_qform hg
  rwa [hz, qform_smul, qform_bw, mul_one] at hq

theorem tor_bw {r : H} (hr : levi r) (hd : dot r d = 4) (z : S) :
    (tor canonical r z).mulVec (bw S) = z • bw S := by
  have h₀ : dot r (canonical 0) = 4 := by rw [canonical_d, hd]
  have h₁ : dot r (canonical 55) = -4 := by
    rw [show (55 : I) = (0 : I).rev by decide, dot_rev hr, h₀]
  funext i
  rw [tor, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = 0 ∨ i = 55
  · rcases h with rfl|rfl
    · simp [h₀]
    · simp [h₁]
  · simp [bw,h]

theorem tor_sq {r : H} {z : S} (hz : z^2 = 1) : tor canonical r z * tor canonical r z = 1 := by
  unfold tor
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split
    · simp
    · exact (sq z).symm.trans hz
  · rw [Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]

end CPMS
end
end

section
/- Extension of each root translation from field-valued points to every
   coefficient algebra by polynomial interpolation in its parameter. -/
noncomputable section
namespace CPMS
open MvPolynomial
variable {k S : Type} [Field k] [CommRing S]

def shiftPoly (k : Type) [Field k] (r : H) (p : I × I) : Polynomial (R k) :=
  Polynomial.C (MvPolynomial.X p) + Polynomial.X * Polynomial.C
    (∑ i : I, if canonical p.1 = canonical i + r then MvPolynomial.X (i,p.2) else 0)

def translateRoot (k : Type) [Field k] (r : H) : R k →+* Polynomial (R k) :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C) (shiftPoly k r)

theorem shiftPoly_eval (c : k →+* S) (g : M S) (r : H) (s : S) (p : I × I) :
    Polynomial.eval₂ (eval₂Hom c (coord g)) s (shiftPoly k r p) =
    coord ((1 + sh r s) * g) p := by
  rw [shiftPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_C, eval₂Hom_X', map_sum, Finset.mul_sum, add_mul, one_mul]
  simp only [coord, Matrix.add_apply, Matrix.mul_apply, sh, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp
  rfl

theorem translateRoot_eval (c : k →+* S) (g : M S) (r : H) (s : S) (f : R k) :
    Polynomial.eval₂ (eval₂Hom c (coord g)) s (translateRoot k r f) =
      eval₂Hom c (coord ((1 + sh r s) * g)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [translateRoot, eval₂Hom_C, RingHom.comp_apply, Polynomial.eval₂_C, eval₂Hom_C, eval₂Hom_C]
  | add f h ih ih' => rw [map_add, Polynomial.eval₂_add, ih, ih', map_add]
  | mul_X f p ih =>
    rw [map_mul, Polynomial.eval₂_mul, ih, map_mul, eval₂Hom_X']
    rw [translateRoot, eval₂Hom_X', shiftPoly_eval]

theorem translateRoot_mem [Infinite k] {r : H} (hr : levi r) {f : R k}
    (hf : f ∈ J k canonical) (n : ℕ) :
    (translateRoot k r f).coeff n ∈ J k canonical := by
  apply mem_J.mpr
  intro g hg
  have he : (translateRoot k r f).map (eval (coord g)) = 0 := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_map, Polynomial.eval_zero]
    exact (translateRoot_eval (RingHom.id k) g r s f).trans
      (mem_J.mp hf _ (mul_mem (X_mem hr s) hg))
  rw [← Polynomial.coeff_map, he, Polynomial.coeff_zero]

theorem pt_J_shift [IsAlgClosed k] [Algebra k S] {r : H} (hr : levi r)
    (s : S) {g : M S} (hg : pt k (J k canonical) g) :
    pt k (J k canonical) ((1 + sh r s) * g) := by
  intro f hf
  have hm : (translateRoot k r f).map (eval₂Hom (algebraMap k S) (coord g)) = 0 := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact hg _ (translateRoot_mem hr hf n)
  rw [← translateRoot_eval, ← Polynomial.eval_map, hm, Polynomial.eval_zero]

end CPMS
end
end

section
/- Rank-one Weyl words over a commutative ring.  Keeping the minus signs
   explicit avoids any characteristic or nontriviality assumption on S. -/
noncomputable section
namespace CPMS.TorWord

variable {S : Type} [CommRing S] {r : H}

def word (r : H) (z : S) : M S :=
  (1 + sh r z) * ((1 + sh (-r) (-z)) * (1 + sh r z))

theorem word_mul (r : H) (z : S) (g : M S) :
    word r z * g = (1 + sh r z) * ((1 + sh (-r) (-z)) * ((1 + sh r z) * g)) := by
  rw [word, Matrix.mul_assoc, Matrix.mul_assoc]

theorem hit {i j : I} (h : canonical i = canonical j + r)
    (s : S) (g : M S) (m : I) :
    ((1 + sh r s) * g) i m = g i m + s * g j m := by
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [sh, h]
  · intro l _ hn
    have hl : canonical i ≠ canonical l + r := by
      intro he
      exact hn (canonical_injective (add_right_cancel (he.symm.trans h)))
    simp [sh, hl]
  · simp

theorem miss (hr : levi r) {i : I} (hi : dot r (canonical i) ≠ 4)
    (s : S) (g : M S) (m : I) : ((1 + sh r s) * g) i m = g i m := by
  have h : (sh r s * g) i m = 0 := sh_vanish hr s (fun t => g t m) hi
  rw [add_mul, one_mul, Matrix.add_apply, h, add_zero]

theorem word_pair (hr : levi r) {i j : I} (h : canonical i = canonical j + r)
    {z : S} (hz : z ^ 2 = 1) (g : M S) (m : I) :
    (word r z * g) i m = z * g j m ∧ (word r z * g) j m = -z * g i m := by
  have hm : canonical j = canonical i + -r := by rw [h, add_neg_cancel_right]
  have hi : dot (-r) (canonical i) ≠ 4 := by rw [(shifted_dot (levi_neg hr) hm).2]; decide
  have hj : dot r (canonical j) ≠ 4 := by rw [(shifted_dot hr h).2]; decide
  have hzz : (-z) * z = -1 := by rw [neg_mul, ← sq, hz]
  have lower (a b : S) : b + -z * (a + z * b) = -z * a := by
    rw [mul_add, ← mul_assoc, hzz]
    ring
  rw [word_mul]
  simp only [hit h, hit hm, miss hr hj, miss (levi_neg hr) hi, lower, and_true]
  rw [← mul_assoc, mul_neg, ← sq, hz]
  ring

theorem word_neutral (hr : levi r) {i : I} (hi : dot r (canonical i) = 0)
    (z : S) (g : M S) (m : I) : (word r z * g) i m = g i m := by
  have h₁ : dot r (canonical i) ≠ 4 := by omega
  have h₂ : dot (-r) (canonical i) ≠ 4 := by rw [dot_comm, dot_neg, dot_comm, hi]; decide
  rw [word_mul, miss hr h₁, miss (levi_neg hr) h₂, miss hr h₁]

theorem tor_entry (r : H) (z : S) (i m : I) :
    tor canonical r z i m =
      (if dot r (canonical i) = 0 then 1 else z) * (1 : M S) i m := by
  by_cases h : i = m
  · subst m
    simp [tor]
  · simp [tor, h]

theorem product (hr : levi r) {z : S} (hz : z ^ 2 = 1) :
    word r z * word r (-1 : S) = tor canonical r z := by
  have h1 : (-1 : S) ^ 2 = 1 := by ring
  ext i m
  rw [tor_entry]
  rcases canonical_pairing hr i with hi | hi | hi
  · obtain ⟨j, hj⟩ := (shift_iff hr i).mpr hi
    have hu := (word_pair hr hj h1 (1 : M S) m).1
    rw [mul_one] at hu
    rw [(word_pair hr hj hz _ m).2, hu, hi]
    norm_num
  · rw [word_neutral hr hi]
    have hu := word_neutral hr hi (-1 : S) 1 m
    rw [mul_one] at hu
    rw [hu, hi]
    simp
  · obtain ⟨j, hj⟩ := shift_back hr hi
    have hu := (word_pair hr hj h1 (1 : M S) m).2
    rw [mul_one] at hu
    rw [(word_pair hr hj hz _ m).1, hu, hi]
    norm_num

end CPMS.TorWord
end
end

section
namespace CPMS

theorem pt_J_word {k S : Type} [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
    {r : H} (hr : levi r) (z : S) {g : M S} (hg : pt k (J k canonical) g) :
    pt k (J k canonical) (TorWord.word r z * g) := by
  rw [TorWord.word_mul]
  exact pt_J_shift hr z (pt_J_shift (levi_neg hr) (-z) (pt_J_shift hr z hg))

theorem pt_J_tor {k S : Type} [Field k] [CharP k 2] [IsAlgClosed k] [CommRing S]
    [Algebra k S] {r : H} (hr : levi r) {z : S} (hz : z ^ 2 = 1) {g : M S}
    (hg : pt k (J k canonical) g) :
    pt k (J k canonical) (tor canonical r z * g) := by
  rw [← TorWord.product hr hz, Matrix.mul_assoc]
  exact pt_J_word hr z (pt_J_word hr (-1 : S) hg)

end CPMS
end

section
noncomputable section
namespace CPMS
open MvPolynomial
variable {k S : Type} [Field k] [CharP k 2] [IsAlgClosed k] [CommRing S] [Algebra k S]

theorem pt_J_one (k S : Type) [Field k] [CommRing S] [Algebra k S] :
    pt k (J k canonical) (1 : M S) := by
  intro f hf
  have h : eval₂Hom (algebraMap k S) (coord (1 : M S)) =
      (algebraMap k S).comp (eval (coord (1 : M k))) := by
    ext i
    · simp
    · simp [coord, Matrix.one_apply]
  rw [h, RingHom.comp_apply, mem_J.mp hf _ (one_mem _), map_zero]

theorem tor_point {r : H} (hr : levi r) (hd : dot r d = 4)
    (z : S) (hz : z^2 = 1) : pt k (B k canonical) (tor canonical r z) := by
  apply (pt_B_ring _ _).mpr
  exact ⟨by simpa only [mul_one] using pt_J_tor hr hz (pt_J_one k S),
    z, tor_bw hr hd z⟩

theorem tor_factor {r : H} (hr : levi r) (hd : dot r d = 4) (g : M S) :
    pt k (B k canonical) g ↔ ∃! p : S × M S,
      p.1 ^ 2 = 1 ∧ pt k (A k canonical) p.2 ∧ tor canonical r p.1 * p.2 = g := by
  have acts (z : S) (b : M S) (hb : pt k (A k canonical) b) :
      (tor canonical r z * b).mulVec (bw S) = z • bw S := by
    rw [← Matrix.mulVec_mulVec, ((pt_A_ring _ _).mp hb).2, tor_bw hr hd]
  constructor
  · intro hb
    obtain ⟨hg,z,hz⟩ := (pt_B_ring _ _).mp hb
    have hu := scale_sq hg hz
    have hinv : tor canonical r z * (tor canonical r z * g) = g := by
      rw [← mul_assoc, tor_sq hu, one_mul]
    have ha : pt k (A k canonical) (tor canonical r z * g) := by
      refine (pt_A_ring _ _).mpr ⟨pt_J_tor hr hu hg, ?_⟩
      rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul, tor_bw hr hd, smul_smul,
        ← sq, hu, one_smul]
    refine ⟨(z,tor canonical r z * g), ⟨hu,ha,hinv⟩, ?_⟩
    rintro ⟨t,b⟩ ⟨_,hb',hb⟩
    change tor canonical r t * b = g at hb
    have ht : t = z := scale_eq ((acts t b hb').symm.trans (by rw [hb,hz]))
    subst t
    rw [← hb, ← mul_assoc, tor_sq hu, one_mul]
  · rintro ⟨⟨z,b⟩,⟨hz,ha,hg⟩,_⟩
    change tor canonical r z * b = g at hg
    subst g
    exact (pt_B_ring _ _).mpr ⟨pt_J_tor hr hz ((pt_A_ring _ _).mp ha).1, z, acts z b ha⟩

theorem line_radical (hA : (A k canonical).IsRadical) :
    (B k canonical).radical = A k canonical := by
  have he : zeroLocus k (B k canonical) = zeroLocus k (A k canonical) := by
    ext x
    let g : M k := Matrix.of fun i j => x (i,j)
    change pt k (B k canonical) g ↔ pt k (A k canonical) g
    rw [pt_A_ring, pt_B_ring]
    refine and_congr_right fun hg => ?_
    constructor
    · rintro ⟨z,hz⟩
      have hu := scale_sq hg hz
      have h0 : (z+1)^2 = 0 := by
        rw [add_sq, hu, one_pow, CharTwo.two_eq_zero, zero_mul, zero_mul, add_zero, CharTwo.add_self_eq_zero]
      have he : z = 1 := CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rwa [he, one_smul] at hz
    · intro h
      exact ⟨1,by rw [one_smul,h]⟩
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), he, vanishingIdeal_zeroLocus_eq_radical]
  exact hA.radical

end CPMS
end
end

section
namespace CPMS

theorem canonical_result (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    Result k canonical := by
  obtain ⟨hA, hdim, ht⟩ := translated_result k (tang_A_le (k := k))
  refine ⟨line_radical hA, hdim, ht, ?_⟩
  intro r hr hd
  have hy := torus_tangent (k := k) hr hd (fun _ _ _ z hz => tor_point hr hd z hz)
  exact ⟨hy.1, hy.2.1, hy.2.2, fun _ _ _ g => tor_factor hr hd g⟩

end CPMS
end
