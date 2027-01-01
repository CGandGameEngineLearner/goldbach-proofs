import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Weyl
import Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.StableLang

/- Root subgroups over constants and coordinates on each positive height. -/

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading
open scoped Classical

variable {l Γ : Type} [Field l] [Group Γ] {n r : ℕ}
    {L : Subgroup (M l n)ˣ} {w u : Fin n → Lattice r}
    {a : Lattice r} {t : M l n}

lemma pin_rot_lie (s : Equiv.Perm (Fin n))
    (hs : ∀ x ∈ L, ∃ y ∈ L, y.val = rot s x.val) (ht : pin L u a t) :
    lie (mats L) (rot s t) := by
  let f := fun j : IX n => (true,s j.1,s j.2)
  intro p hp
  have hz : vanish L (MvPolynomial.rename f p) := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hs x hx
    have hv := hp _ (mats_mem hy)
    rw [he] at hv
    rw [MvPolynomial.eval_rename]
    exact hv
  have e := ht.2.2 _ hz
  rw [MvPolynomial.eval₂_rename] at e
  simpa only [Function.comp_def,coord,f,↓reduceIte,Matrix.one_apply,
    Equiv.apply_eq_iff_eq,rot,Matrix.of_apply,mul_comm Polynomial.X] using e

lemma pair_right_sub (x y z : Lattice r) :
    pairing x (y - z) = pairing x y - pairing x z := by
  simp only [pairing,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

/-- Distinct translates of a pinned tangent vector agree on every common
nonzero entry. This rules out cancellation in an orbit sum. -/
lemma pin_overlap (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j))
    (ht : pin L u a t)
    (hpin : ∀ g, (∀ i, pairing (w (σ g i)) a = pairing (w i) a) → rot (τ g⁻¹) t = t)
    (g : Γ) {i j : Fin n} (hij : t i j ≠ 0) (hm : rot (τ g) t i j ≠ 0) :
    rot (τ g) t = t := by
  have e1 := ht.2.1 i j hij
  have e2 := ht.2.1 (τ g i) (τ g j) hm
  have hf (b : Fin n) : pairing (w (σ g⁻¹ b)) a = pairing (w b) a := by
    have h0 (c : Fin n) : pairing (w b) (u (τ g c)) =
        pairing (w (σ g⁻¹ b)) (u c) := by
      simpa using hp g (σ g⁻¹ b) c
    calc
      _ = pairing (w (σ g⁻¹ b)) (u i - u j) := by rw [e1]
      _ = pairing (w b) (u (τ g i) - u (τ g j)) := by
        rw [pair_right_sub,pair_right_sub,h0,h0]
      _ = _ := by rw [e2]
  simpa only [inv_inv] using hpin g⁻¹ hf

def pinSum (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (t : M l n) :=
  ∑ i ∈ Finset.range (orderOf (τ g)), rot (τ (g ^ i)) t

lemma pinSum_lie (τ : Γ →* Equiv.Perm (Fin n))
    (hs : ∀ γ : Γ, ∀ x ∈ L, ∃ y ∈ L, y.val = rot (τ γ⁻¹) x.val)
    (ht : pin L u a t) (g : Γ) : lie (mats L) (pinSum τ g t) := by
  apply lie_sum (group L)
  intro i _
  exact pin_rot_lie _ (by simpa only [inv_inv] using hs (g ^ i)⁻¹) ht

lemma pinSum_fixed (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (t : M l n) :
    rot (τ g) (pinSum τ g t) = pinSum τ g t := by
  let m := orderOf (τ g)
  ext i j
  let f := fun b : ℕ => rot (τ (g ^ b)) t i j
  have hs (b : ℕ) : rot (τ (g ^ b)) t (τ g i) (τ g j) = f (b+1) := by
    simp only [f,pow_succ,map_mul,rot,Matrix.of_apply,Equiv.Perm.mul_apply]
  have he : f m = f 0 := by
    simp only [f,map_pow,m,pow_orderOf_eq_one,pow_zero]
  have hz := (Finset.sum_range_succ' f m).symm.trans (Finset.sum_range_succ f m)
  rw [he] at hz
  simp only [rot,Matrix.of_apply,pinSum,Matrix.sum_apply]
  change (∑ b ∈ Finset.range m, rot (τ (g ^ b)) t (τ g i) (τ g j)) =
    ∑ b ∈ Finset.range m, f b
  simp only [hs]
  exact add_right_cancel hz

lemma pinSum_nonzero [CharZero l] (σ τ : Γ →* Equiv.Perm (Fin n))
    (hp : ∀ g i j, pairing (w (σ g i)) (u (τ g j)) = pairing (w i) (u j))
    (ht : pin L u a t)
    (hpin : ∀ g, (∀ i, pairing (w (σ g i)) a = pairing (w i) a) → rot (τ g⁻¹) t = t)
    (g : Γ) : pinSum τ g t ≠ 0 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, t i j ≠ 0 := by
    by_contra! he
    exact ht.1 (Matrix.ext he)
  let S := Finset.range (orderOf (τ g))
  let f := fun b : ℕ => rot (τ (g ^ b)) t i j
  let U := S.filter fun b => f b ≠ 0
  have h0 : f 0 = t i j := by simp [f,rot]
  have hu : U.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (orderOf_pos (τ g)),h0.symm ▸ hij⟩⟩
  have hval : pinSum τ g t i j = (U.card : l) * t i j := by
    rw [pinSum,Matrix.sum_apply]
    change (∑ b ∈ S, f b) = _
    calc
      _ = ∑ b ∈ U, f b := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro b hb hn
        exact Classical.byContradiction fun h => hn (Finset.mem_filter.mpr ⟨hb,h⟩)
      _ = ∑ _b ∈ U, t i j := by
        apply Finset.sum_congr rfl
        intro b hb
        have hn : f b ≠ 0 := (Finset.mem_filter.mp hb).2
        exact congrArg (fun Y : M l n => Y i j) (pin_overlap σ τ hp ht hpin (g^b) hij hn)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  intro hz
  rw [hz,Matrix.zero_apply] at hval
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hu).ne') hij hval.symm

lemma pinSum_grade (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (ht : pin L u a t)
    (v : Lattice r) (hf : ∀ i, grade u v (τ g i) = grade u v i)
    (i j : Fin n) (hne : pinSum τ g t i j ≠ 0) :
    grade u v i - grade u v j = pairing a v := by
  have hf' (b : ℕ) (i : Fin n) : grade u v (τ (g ^ b) i) = grade u v i := by
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ',map_mul,Equiv.Perm.mul_apply,hf,ih]
  by_contra hz
  apply hne
  rw [pinSum,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_contra hn
  have he := ht.2.1 (τ (g^b) i) (τ (g^b) j) hn
  apply hz
  rw [← he,pairing_sub]
  exact (congrArg₂ (· - ·) (hf' b i) (hf' b j)).symm

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading

variable {k l Γ : Type} [Field k] [Field l] [Group Γ]
    {n r : ℕ} {G : Subgroup (M k n)ˣ} {L : Subgroup (M l n)ˣ}
    {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

lemma model.regular_move [IsAlgClosed k] (hG : model G w D)
    (e : Lattice r) (hr : ∀ d ∈ D, pairing d.1 e ≠ 0)
    {y : (M k n)ˣ} (hy : y ∈ G) (hn : y ∈ Subgroup.normalizer (torGroup G))
    (ht : y ∉ torGroup G) :
    ∃ i j, y.val i j ≠ 0 ∧ grade w e i ≠ grade w e j := by
  by_contra! h
  have hb : block (grade w e) y.val := by
    intro i j he
    exact Classical.byContradiction fun hm => he (h i j hm)
  have hc := WC.regular_central (group G) hG.irreducible hG.isClosed hG.param hG.maximal
  exact ht ⟨mats_mem hy,hc _ (hG.grade_co e) (hG.regular e hr) _ (torGroup_normal hy hn) hb⟩

lemma match_shift {x : (M l n)ˣ} {y : (M k n)ˣ} (hy : y ∈ G)
    (hm : ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 →
      pairing (w a) (u b) = pairing (w i) (u j))
    {A : Lattice r ≃ₗ[ℤ] Lattice r}
    (hA : ∀ e i a, y.val i a ≠ 0 → pairing (w i) (A e) = pairing (w a) e)
    (e : Lattice r) :
    WN.Rel (grade u (dualHeight w (A e))) (grade u (dualHeight w e)) x.val := by
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
  intro j b hjb
  unfold grade
  rw [pairing_dualHeight,pairing_dualHeight,
    ← Equiv.sum_comp π (fun i => pairing (w i) e * pairing (w i) (u b))]
  apply Finset.sum_congr rfl
  intro i _
  rw [hA _ i _ (hπ i),hm i j _ b (hπ i) hjb]

def Pinned (L : Subgroup (M l n)ˣ) (w u : Fin n → Lattice r)
    (D : Finset (Lattice r × Lattice r)) (h : Lattice r)
    (σ τ : Γ →* Equiv.Perm (Fin n)) : Prop :=
  ∀ d, SimpleRoot D h d → ∀ t, pin L u d.2 t → ∀ γ : Γ,
    (∀ i, pairing (w (σ γ i)) d.2 = pairing (w i) d.2) → rot (τ γ⁻¹) t = t

/-- A pinned positive root orbit pointing against the displaced chamber. -/
theorem pinned_direction [IsAlgClosed k] [IsAlgClosed l] [CharZero l]
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (h : Lattice r) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (hp : ∀ γ i j, pairing (w (σ γ i)) (u (τ γ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ g i) = grade w h i)
    (hs : ∀ γ : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ γ⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    {x : (M l n)ˣ} (hx : x ∈ L) (hn : x ∈ Subgroup.normalizer (torGroup L))
    (ht : x ∉ torGroup L) {z z' : Fin r → lˣ}
    (he : tor u z' = x.val * tor u z * rot (τ g) x.inv) :
    ∃ (v' : Lattice r) (X : M l n) (p q : ℤ),
      WN.Rel (grade u v') (grade u (dualHeight w h)) x.val ∧
      WG.lie (mats L) X ∧ X ≠ 0 ∧ 0 < p ∧ 0 < q ∧ rot (τ g) X = X ∧
      ∀ i j, X i j ≠ 0 → grade u (dualHeight w h) i - grade u (dualHeight w h) j = p ∧
        grade u v' j - grade u v' i = q := by
  obtain ⟨y,hy,hyn,hm⟩ := hG.match_normal hL hx hn
  obtain ⟨A,hA,_⟩ := match_lattice hG hL hx hy hm
  have hshift := match_shift hy hm hA h
  have hyt : y ∉ torGroup G := by
    intro hyT
    obtain ⟨i,j,hij,hne⟩ := hL.regular_move _ (hG.gram_regular_swap h hr) hx hn ht
    have hd := (show T (mats G) y.val from hyT).2
    obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group G).det (mats_mem hy))
    have eq : A h = h := by
      apply hG.pair_ext
      intro b
      have eb : b = π b := Classical.byContradiction fun hb => hπ b (hd b (π b) hb)
      exact (hA h b _ (hπ b)).trans (congrArg (fun i => pairing (w i) h) eb.symm)
    rw [eq] at hshift
    exact hne (hshift i j hij)
  obtain ⟨d,hd,hneg⟩ := hG.simple_descent h (A h) hr hy hyn hyt
    (fun i j hij => hA h i j hij)
  have hd' : d ∈ D := (Finset.mem_filter.mp hd.1).1
  have hp' : 0 < pairing d.1 h := (Finset.mem_filter.mp hd.1).2
  have hdu : (d.2,d.1) ∈ D.image Prod.swap := Finset.mem_image.mpr ⟨d,hd',rfl⟩
  obtain ⟨t,hpin'⟩ := ((hL.2.2.2.2.2.2 d.2 d.1).mp hdu).1.2
  let v := dualHeight w h
  let v' := dualHeight w (A h)
  have hf' := match_fixed hG hL (σ g) (τ g) (hp g) hx hy he hm hA hf
  have hτ := grade_dualHeight w u h (σ g) (τ g) (hp g) hf
  have hτ' := grade_dualHeight w u (A h) (σ g) (τ g) (hp g) hf'
  have hneg' : pairing d.2 v' < 0 := by
    have h0 := hG.gram_identity (A h) hd'
    have h1 := mul_neg_of_pos_of_neg (hG.gram_square_pos hd') hneg
    unfold v'
    omega
  refine ⟨v',pinSum τ g t,pairing d.2 v,-pairing d.2 v',hshift,
    pinSum_lie τ hs hpin' g,pinSum_nonzero σ τ hp hpin' (hpin d hd t hpin') g,
    (hG.gram_pos h hd').mpr hp',neg_pos.mpr hneg',pinSum_fixed τ g t,?_⟩
  intro i j hij
  refine ⟨pinSum_grade τ g hpin' v hτ i j hij,?_⟩
  have h0 := pinSum_grade τ g hpin' v' hτ' i j hij
  exact (neg_sub _ _).symm.trans (congrArg Neg.neg h0)

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading

variable {k : Type} [Field k] {n r : ℕ} {L : Subgroup (M k n)ˣ}
    {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

def score (v v' : Fin n → ℤ) : ℤ := ∑ i, v i * v' i

lemma score_gain (v v' : Fin n → ℤ) (π : Equiv.Perm (Fin n))
    {p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hb : ∀ i, q * v i + p * v' i = q * v (π i) + p * v' (π i))
    (hm : ∃ i, v i ≠ v (π i)) :
    score v v' < score v (v' ∘ π) := by
  have e : 2*p * (score v (v' ∘ π) - score v v') =
      q * (∑ i, (v i - v (π i)) ^ 2) + q * ((∑ i, v i ^ 2) - ∑ i, v (π i) ^ 2) := by
    unfold score
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply]
    linear_combination -2 * v i * hb i
  rw [Equiv.sum_comp π (fun i => v i ^ 2),sub_self,mul_zero,add_zero] at e
  obtain ⟨i,hi⟩ := hm
  have ht : 0 < ∑ j, (v j - v (π j)) ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
  have hs := mul_pos hq ht
  rw [← e] at hs
  exact sub_pos.mp (pos_of_mul_pos_right hs (by omega))

lemma model.normal_grade_perm [Infinite k] (h : model L u D) {y : (M k n)ˣ}
    (hy : y ∈ L) (hn : y ∈ Subgroup.normalizer (torGroup L)) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, y.val i (π i) ≠ 0) ∧
      ∀ a : Lattice r, WN.Rel (grade u a ∘ π) (grade u a) y.val := by
  let Y : WY.Norm (mats L) := ⟨y.val,torGroup_normal hy hn⟩
  let σ : ModelW L := ⟨onT (group L) Y,Y,rfl⟩
  obtain ⟨π,hπ⟩ := WY.nz_perm y.val ((group L).det (mats_mem hy))
  refine ⟨π,hπ,?_⟩
  intro a i j hij
  have hw : u (π i) = u j :=
    (h.coord_entry Y σ rfl (i := i) (a := π i) (hπ i)).symm.trans
      (h.coord_entry Y σ rfl (i := i) (a := j) hij)
  exact congrArg (fun b => pairing b a) hw

lemma rel_product {v v' v'' : Fin n → ℤ} {x y : M k n}
    (hy : WN.Rel v'' v' y) (hx : WN.Rel v' v x) : WN.Rel v'' v (y*x) := by
  intro i j hij
  by_contra hn
  apply hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases h1 : y i a = 0
  · rw [h1,zero_mul]
  by_cases h2 : x a j = 0
  · rw [h2,mul_zero]
  exact False.elim (hn ((hy i a h1).trans (hx a j h2)))

lemma rel_unique {v a b : Fin n → ℤ} {x : (M k n)ˣ} (hx : x ∈ L)
    (ha : WN.Rel a v x.val) (hb : WN.Rel b v x.val) : a = b := by
  obtain ⟨π,hπ⟩ := WY.nz_perm x.val ((group L).det (mats_mem hx))
  funext i
  exact (ha i _ (hπ i)).trans (hb i _ (hπ i)).symm

lemma model.score_move [IsAlgClosed k] (h : model L u D)
    (a a' : Lattice r) (hr : ∀ d ∈ D, pairing d.1 a ≠ 0)
    {p q : ℤ} (hp : 0 < p) (hq : 0 < q) {y : (M k n)ˣ}
    (hy : y ∈ L) (hn : y ∈ Subgroup.normalizer (torGroup L))
    (ht : y ∉ torGroup L)
    (hb : block (fun i => q * grade u a i + p * grade u a' i) y.val) :
    ∃ π : Equiv.Perm (Fin n), WN.Rel (grade u a' ∘ π) (grade u a') y.val ∧
      score (grade u a) (grade u a') < score (grade u a) (grade u a' ∘ π) := by
  obtain ⟨π,hπ,hrel⟩ := h.normal_grade_perm hy hn
  refine ⟨π,hrel a',score_gain _ _ _ hp hq ?_ ?_⟩
  · intro i
    exact Classical.byContradiction fun hne => hπ i (hb i (π i) hne)
  · obtain ⟨i,j,hij,hne⟩ := h.regular_move a hr hy hn ht
    exact ⟨i,fun he => hne (he.trans (hrel a i j hij))⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading WeylStep

variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

/-- The two reflection identities on b and c give the squared norm
of b-c equal to zero, even if the representation has repeated weights. -/
theorem model.coroot_unique (hG : model G w D) {a b c : Lattice r}
    (hb : (a,b) ∈ D) (hc : (a,c) ∈ D) : b = c := by
  have hb2 := ((hG.2.2.2.2.2.2 a b).mp hb).2.1
  have hc2 := ((hG.2.2.2.2.2.2 a c).mp hc).2.1
  have eb := hG.gram_identity c hb
  have ec := hG.gram_identity b hc
  change 2 * pairing b (dualHeight w c) = (∑ i, pairing (w i) b ^ 2) * pairing a c at eb
  change 2 * pairing c (dualHeight w b) = (∑ i, pairing (w i) c ^ 2) * pairing a b at ec
  rw [pairing_dualHeight,hc2] at eb
  rw [pairing_dualHeight,hb2] at ec
  have hz : ∑ i, (pairing (w i) b - pairing (w i) c)^2 = 0 := by
    calc
      _ = ((∑ i, pairing (w i) b ^ 2) - ∑ i, pairing (w i) c * pairing (w i) b) +
          ((∑ i, pairing (w i) c ^ 2) - ∑ i, pairing (w i) b * pairing (w i) c) := by
        rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by omega
  apply hG.pair_ext
  intro i
  by_contra hne
  have hpos : 0 < ∑ j, (pairing (w j) b - pairing (w j) c)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  exact hpos.ne' hz

lemma lie_of_pin {a : Lattice r} {t : M k n} (ht : pin G w a t) :
    lie (mats G) t := by
  have hr (x : M k n) : rot (1 : Equiv.Perm (Fin n)) x = x := by
    ext i j
    simp [rot]
  have he := pin_rot_lie (1 : Equiv.Perm (Fin n)) (fun x hx => ⟨x,hx,(hr x.val).symm⟩) ht
  rwa [hr] at he

lemma model.inverse_grade (hG : model G w D) {y : (M k n)ˣ}
    (hy : y ∈ G) (hn : y ∈ Subgroup.normalizer (torGroup G))
    {A : Lattice r → Lattice r}
    (hA : ∀ e i j, y.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e) :
    ∀ e i j, y.val⁻¹ i j ≠ 0 → pairing (w i) e = pairing (w j) (A e) := by
  let Y : WY.Norm (mats G) := ⟨y.val,torGroup_normal hy hn⟩
  let σ : ModelW G := ⟨onT (group G) Y,Y,rfl⟩
  intro e
  let H : CW (group G) := ⟨grade w e,hG.grade_co e⟩
  obtain ⟨ha,hb⟩ := moved_entries σ Y rfl H
  have eq : (actLinear σ H).val = grade w (A e) :=
    rel_unique (v := grade w e) hy ha (fun i j h => hA e i j h)
  rw [eq] at hb
  exact hb

/-- Conjugate a pinned tangent vector and select a nonzero entry.
The weight relation on the normalizer transports the root integrally. -/
lemma model.transport_root (hG : model G w D) {y : (M k n)ˣ}
    (hy : y ∈ G) (hn : y ∈ Subgroup.normalizer (torGroup G))
    {A : Lattice r → Lattice r}
    (hA : ∀ e i j, y.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e)
    {a b : Lattice r} (hd : (a,b) ∈ D) :
    ∃ d : ↥D, ∀ e, pairing d.val.1 (A e) = pairing a e := by
  obtain ⟨⟨_,t,ht⟩,hab,_⟩ := (hG.2.2.2.2.2.2 a b).mp hd
  let t' := y.val * t * y.val⁻¹
  have hl : lie (mats G) t' := lie_conj (group G) (lie_of_pin ht) (mats_mem hy)
  have nz : t' ≠ 0 := by
    intro he
    have hd' := (group G).det (mats_mem hy)
    have eq : y.val⁻¹ * t' * y.val = t := by
      unfold t'
      rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ hd',
        Matrix.nonsing_inv_mul_cancel_right _ _ hd']
    rw [he,mul_zero,zero_mul] at eq
    exact ht.1 eq.symm
  obtain ⟨i,j,hij⟩ : ∃ i j, t' i j ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext h)
  have ex : ∃ s v, y.val i s ≠ 0 ∧ t s v ≠ 0 ∧ y.val⁻¹ v j ≠ 0 := by
    by_contra! hno
    apply hij
    unfold t'
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : y.val⁻¹ v j = 0
    · rw [hv,mul_zero]
    suffices he : (y.val * t) i v = 0 by rw [he,zero_mul]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : y.val i s = 0
    · rw [hs,zero_mul]
    by_cases htv : t s v = 0
    · rw [htv,mul_zero]
    exact False.elim (hv (hno s v hs htv))
  obtain ⟨s,v,hs,htv,hv⟩ := ex
  have he (e : Lattice r) : pairing (w i - w j) (A e) = pairing a e := by
    rw [pairing_sub,hA e i s hs,← hG.inverse_grade hy hn hA e v j hv,
      ← pairing_sub,ht.2.1 s v htv]
  have hne : i ≠ j := by
    intro h
    have hz := he b
    rw [h,sub_self,hab] at hz
    simp [pairing] at hz
  obtain ⟨d,hd'⟩ := hG.root_of_entry hl hne hij
  exact ⟨⟨(w i - w j,d),hd'⟩,he⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

lemma pairing_left_neg (a e : Lattice r) : pairing (-a) e = -pairing a e := by
  simp only [pairing,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

lemma model.root_ext (hG : model G w D) {d d' : ↥D}
    (he : ∀ e, pairing d.val.1 e = pairing d'.val.1 e) : d = d' := by
  obtain ⟨⟨a,b⟩,hb⟩ := d
  obtain ⟨⟨c,v⟩,hv⟩ := d'
  have e : a = c := by
    apply hG.pair_ext
    intro i
    rw [pair_flip (w i) a,pair_flip (w i) c]
    exact he (w i)
  subst c
  have ev := hG.coroot_unique hb hv
  subst v
  rfl

theorem model.root_permutation (hG : model G w D) {y : (M k n)ˣ}
    (hy : y ∈ G) (hn : y ∈ Subgroup.normalizer (torGroup G))
    {A : Lattice r ≃ₗ[ℤ] Lattice r}
    (hA : ∀ e i j, y.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e) :
    ∃ s : ↥D ≃ ↥D, ∀ (d : ↥D) e, pairing (s d).val.1 (A e) = pairing d.val.1 e := by
  choose f hf using fun d : ↥D => hG.transport_root hy hn (A := A) hA
    (a := d.val.1) (b := d.val.2) d.property
  have hi : Function.Injective f := by
    intro d d' he
    apply hG.root_ext
    intro e
    rw [← hf d e,← hf d' e,he]
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,hf⟩

theorem model.neg_root (hG : model G w D) {a b : Lattice r}
    (hd : (a,b) ∈ D) : (-a,-b) ∈ D := by
  obtain ⟨_,hp,g,hg,he⟩ := (hG.2.2.2.2.2.2 a b).mp hd
  obtain ⟨ρ,hρ⟩ := hG.weyl_reflect hd
  obtain ⟨Y,hY⟩ := ρ.property
  obtain ⟨y,hy,ey⟩ := Y.property.1
  have hn : normal (mats G) y.val := ey.symm ▸ Y.property
  let A := fun e : Lattice r => e - pairing a e • b
  have hA (e : Lattice r) (i j : Fin n) (hij : y.val i j ≠ 0) :
      pairing (w i) (A e) = pairing (w j) e := by
    rw [ey] at hij
    have hw := hG.coord_entry Y ρ hY hij
    have hh : pairing (w (WY.coord ρ i)) e =
        pairing (w i) e - pairing (w i) b * pairing a e := hρ i e
    rw [hw] at hh
    rw [show A e = e - pairing a e • b from rfl,pair_right_sub,pair_right_smul,
      mul_comm (pairing a e)]
    exact hh.symm
  have hn' (e : Lattice r) : pairing a (A e) = -pairing a e := by
    unfold A
    rw [pair_right_sub,pair_right_smul,hp]
    ring
  have hi (e : Lattice r) : A (A e) = e := by
    change A e - pairing a (A e) • b = e
    rw [hn',neg_smul]
    unfold A
    abel
  obtain ⟨d,hd'⟩ := hG.transport_root hy (normal_torGroup hn) hA hd
  have hneg : d.val.1 = -a := by
    apply hG.pair_ext
    intro i
    have ee := hd' (A (w i))
    rw [hi,hn'] at ee
    rw [pair_flip (w i) d.val.1,pair_flip (w i) (-a),pairing_left_neg]
    exact ee
  have hr := ((hG.2.2.2.2.2.2 d.val.1 d.val.2).mp d.property).1
  rw [hneg] at hr
  apply (hG.2.2.2.2.2.2 (-a) (-b)).mpr
  refine ⟨hr,?_,g,hg,?_⟩
  · simpa only [pairing,Pi.neg_apply,neg_mul_neg] using hp
  intro t
  have hc : chi t (-a) = (chi t a)⁻¹ := by
    simp only [chi,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]
  rw [he,hc]
  simp only [Pi.neg_apply,zpow_neg,inv_zpow,inv_inv]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC

variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {i j : Fin n} {x : M k n} {α : Lattice r}

def RootSupport (w : Fin n → Lattice r) (α : Lattice r) (x : M k n) : Prop :=
  ∀ a b, x a b ≠ 0 → ∃ m : ℕ, w a - w b = m • α

lemma pairing_nsmul (a b : Lattice r) (m : ℕ) :
    pairing (m • a) b = pairing a b * (m : ℤ) := by
  simp only [pairing,Pi.smul_apply,nsmul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [IsAlgClosed k]

lemma model.pure_entry (hG : model G w D) (hw : w i - w j = α)
    (hx : ∀ a b, x a b ≠ 0 → w a - w b = α) :
    OnWeight (mats G) (WG.wt i j) x := by
  intro a b hn v hv
  obtain ⟨e,rfl⟩ := hG.coordinates v hv
  change pairing (w a) e - pairing (w b) e = pairing (w i) e - pairing (w j) e
  rw [← pairing_sub,← pairing_sub,hx a b hn,hw]

lemma model.line_weight (hG : model G w D) (R : RootLine (mats G) x i j)
    (hw : w i - w j = α) {a b : Fin n} {m : ℕ} (hm : (R.F a b).coeff m ≠ 0) :
    w a - w b = m • α := by
  funext v
  have e := R.align hm _ (hG.coord_co v)
  change w a v - w b v = (w i v - w j v) * (m : ℤ) at e
  rw [← hw,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,nsmul_eq_mul,e,mul_comm]

lemma model.line_support (hG : model G w D) (R : RootLine (mats G) x i j)
    (hw : w i - w j = α) (s : k) : RootSupport w α (R.u s) := by
  intro a b hn
  by_cases hm : ∃ m, (R.F a b).coeff m ≠ 0
  · obtain ⟨m,he⟩ := hm
    exact ⟨m,hG.line_weight R hw he⟩
  push Not at hm
  have hz : R.F a b = 0 := by ext m; rw [hm,Polynomial.coeff_zero]
  exact False.elim (hn (by simp [RootLine.u,hz]))

lemma root_diag (R : RootLine (mats G) x i j) (s : k) (a : Fin n) : R.u s a a = 1 := by
  have h := R.u_high s a a (by rw [sub_self]; exact R.d_pos)
  rw [Matrix.sub_apply,Matrix.one_apply_eq,sub_eq_zero] at h
  exact h

/-- On a first-weight entry the parameter at one is the tangent coefficient. -/
lemma model.line_first (hG : model G w D) (R : RootLine (mats G) x i j)
    (hw : w i - w j = α) {a b : Fin n} (he : w a - w b = α) :
    R.u 1 a b = x a b := by
  by_cases hm : ∃ m, (R.F a b).coeff m ≠ 0
  · obtain ⟨m,hc⟩ := hm
    have h1 := R.align hc R.w R.cw
    obtain ⟨v,hv⟩ := hG.coordinates R.w R.cw
    have eq : R.w a - R.w b = WG.wt i j R.w := by
      rw [← hv]
      change pairing (w a) v - pairing (w b) v = pairing (w i) v - pairing (w j) v
      rw [← pairing_sub,← pairing_sub,he,hw]
    have h2 : (m : ℤ) = 1 := by
      apply mul_left_cancel₀ R.d_pos.ne'
      rw [mul_one,← h1,eq]
    have h3 : m = 1 := by omega
    rw [R.u_mono 1 hc,one_pow,mul_one,h3,R.lin]
  push Not at hm
  have hz : R.F a b = 0 := by ext m; rw [hm,Polynomial.coeff_zero]
  have hx : x a b = 0 := by rw [← R.lin,hz,Polynomial.coeff_zero]
  simp [RootLine.u,hz,hx]

/-- A matrix whose entries have nonnegative integral root weights has no
off-diagonal weight-zero entries. Indeed, its limit along the separating
cocharacter lies in the diagonal torus. -/
lemma model.line_ray (hG : model G w D) (R : RootLine (mats G) x i j)
    (hw : w i - w j = α) {y : M k n} (hy : y ∈ mats G)
    (hd : ∀ a, y a a = 1) (hs : RootSupport w α y) : Ray (mats G) R.w i j y := by
  have slope (a b : Fin n) (hne : y a b ≠ 0) :
      ∃ m : ℕ, ∀ v, co (mats G) v → v a - v b = (v i - v j) * (m : ℤ) := by
    obtain ⟨m,hm⟩ := hs a b hne
    refine ⟨m,?_⟩
    intro v hv
    obtain ⟨e,rfl⟩ := hG.coordinates v hv
    unfold grade
    rw [← pairing_sub,← pairing_sub,hm,hw,pairing_nsmul]
  have hh : WN.High R.w 0 y := by
    intro a b ha
    by_contra hne
    obtain ⟨m,hm⟩ := slope a b hne
    rw [hm R.w R.cw] at ha
    exact (not_le_of_gt ha) (mul_nonneg R.d_pos.le (Int.ofNat_nonneg m))
  have hr : T (mats G) (WC.ray R.w y 0) :=
    WC.ray_diag (group G) hG.isClosed hG.param hG.maximal R.cw R.sep hy hh
  refine ⟨hy,?_,?_⟩
  · intro v hv a b hab
    by_contra hne
    obtain ⟨m,hm⟩ := slope a b hne
    have he := hm v hv.1
    rw [hv.2,sub_self,zero_mul] at he
    exact hab (sub_eq_zero.mp he)
  intro a b hab
  rw [Matrix.sub_apply]
  by_cases eq : a = b
  · subst b
    rw [hd,Matrix.one_apply_eq,sub_self]
  rw [Matrix.one_apply_ne eq,sub_zero]
  by_cases hlt : R.w a - R.w b < 0
  · exact hh a b hlt
  have he : R.w a = R.w b := by omega
  have hz := hr.2 a b eq
  simpa [WC.ray,he] using hz

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {i j : Fin n} {α β : Lattice r} {U : k → G}

structure RootParam (G : Subgroup (M k n)ˣ) (w : Fin n → Lattice r)
    (α : Lattice r) (i j : Fin n) (U : k → G) : Prop where
  pivot : ∀ s, (U s).val.val i j = s
  zero : U 0 = 1
  add : ∀ s t, U (s+t) = U s * U t
  mono : ∀ a b, (∀ s, (U s).val.val a b = 0) ∨
    ∃ m : ℕ, w a - w b = m • α ∧ ∀ s, (U s).val.val a b = (U 1).val.val a b * s^m
  diag : ∀ s a, (U s).val.val a a = 1
  unique : ∀ y : G, (∀ a, y.val.val a a = 1) → RootSupport w α y.val.val →
    U (y.val.val i j) = y
  tangent : ∀ Y, WG.lie (mats G) Y → (∀ a b, Y a b ≠ 0 → w a - w b = α) →
    ∀ a b, Y a b = Y i j * (if w a - w b = α then (U 1).val.val a b else 0)

lemma RootParam.support (h : RootParam G w α i j U) (s : k) :
    RootSupport w α (U s).val.val := by
  intro a b hn
  rcases h.mono a b with hz | ⟨m,hm,_⟩
  · exact False.elim (hn (hz s))
  · exact ⟨m,hm⟩

lemma RootParam.inv (h : RootParam G w α i j U) (s : k) : (U s)⁻¹ = U (-s) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← h.add,add_neg_cancel,h.zero]

lemma RootParam.injective (h : RootParam G w α i j U) : Function.Injective U := by
  intro s t he
  rw [← h.pivot s,← h.pivot t,he]

variable [IsAlgClosed k]

lemma model.root_tangent (hG : model G w D) (hw : w i - w j = α)
    (hp : pairing α β = 2)
    (hm : ∀ a b, (∀ s, (U s).val.val a b = 0) ∨
      ∃ m : ℕ, w a - w b = m • α ∧ ∀ s, (U s).val.val a b = (U 1).val.val a b * s^m)
    (hu : ∀ y : G, (∀ a, y.val.val a a = 1) → RootSupport w α y.val.val →
      U (y.val.val i j) = y)
    (Y : M k n) (hl : lie (mats G) Y) (hY : ∀ a b, Y a b ≠ 0 → w a - w b = α) :
    ∀ a b, Y a b = Y i j * (if w a - w b = α then (U 1).val.val a b else 0) := by
  by_cases hz : Y = 0
  · subst Y
    simp
  obtain ⟨s,t,hst⟩ : ∃ s t, Y s t ≠ 0 := by
    by_contra! he
    exact hz (Matrix.ext he)
  have hs := hY s t hst
  have hne : s ≠ t := by
    intro e
    rw [← hs,e,sub_self] at hp
    simp [pairing] at hp
  obtain ⟨R⟩ := RootLine.exists_line (group G) hG.irreducible hG.isClosed hG.param
    hG.maximal hl (hG.pure_entry hs hY) hne hst
  obtain ⟨z,hz,he⟩ := R.u_mem 1
  let y : G := ⟨z,hz⟩
  have ey : y.val.val = R.u 1 := he
  have hy : U (Y i j) = y := by
    have h0 := hu y (by rw [ey]; exact root_diag R 1)
      (by rw [ey]; exact hG.line_support R hs 1)
    rw [ey,hG.line_first R hs hw] at h0
    exact h0
  intro a b
  by_cases ha : w a - w b = α
  · rw [if_pos ha]
    have h1 : (U (Y i j)).val.val a b = Y a b := by
      rw [hy,ey]
      exact hG.line_first R hs ha
    rw [← h1]
    rcases hm a b with hzero | ⟨m,hm',he'⟩
    · rw [hzero,hzero,mul_zero]
    have h2 : pairing (w a - w b) β = pairing α β := by rw [ha]
    rw [hm',pairing_nsmul,hp] at h2
    have h3 : m = 1 := by omega
    rw [he',h3,pow_one,mul_comm]
  rw [if_neg ha,mul_zero]
  exact Classical.byContradiction fun h => ha (hY a b h)

theorem model.root_param (hG : model G w D) {d : Lattice r × Lattice r} (hd : d ∈ D) :
    ∃ i j, w i - w j = d.1 ∧ ∃ U : k → G, RootParam G w d.1 i j U := by
  obtain ⟨⟨hne,t,ht⟩,hp,_⟩ := (hG.2.2.2.2.2.2 d.1 d.2).mp hd
  obtain ⟨i,j,hij⟩ : ∃ i j, t i j ≠ 0 := by
    by_contra! he
    exact ht.1 (Matrix.ext he)
  have hw := ht.2.1 i j hij
  have hne' : i ≠ j := by
    rintro rfl
    exact hne (hw.symm.trans (sub_self _))
  obtain ⟨R⟩ := rank_line (group G) hG.irreducible hG.isClosed hG.param hG.maximal hG.rank
    (lie_of_pin ht) (hG.pure_entry hw ht.2.1) hne' hij
  have ex (s : k) : ∃ z : G, z.val.val = R.u (s / t i j) := by
    obtain ⟨z,hz,he⟩ := R.u_mem (s / t i j)
    exact ⟨⟨z,hz⟩,he⟩
  choose U hU using ex
  have pivot (s : k) : (U s).val.val i j = s := by
    rw [hU,R.u_coord,mul_comm,div_mul_cancel₀ _ hij]
  have mono (a b : Fin n) : (∀ s, (U s).val.val a b = 0) ∨
      ∃ m : ℕ, w a - w b = m • d.1 ∧ ∀ s, (U s).val.val a b = (U 1).val.val a b * s^m := by
    by_cases hc : ∃ m, (R.F a b).coeff m ≠ 0
    · obtain ⟨m,hm⟩ := hc
      refine Or.inr ⟨m,hG.line_weight R.toRootLine hw hm,?_⟩
      intro s
      rw [hU,hU,R.u_mono _ hm,R.u_mono _ hm,div_pow,div_pow,one_pow]
      simp only [div_eq_mul_inv]
      ring
    push Not at hc
    have hz : R.F a b = 0 := by ext m; rw [hc,Polynomial.coeff_zero]
    exact Or.inl fun s => by rw [hU]; simp [RootLine.u,hz]
  have uniq (y : G) (hy : ∀ a, y.val.val a a = 1)
      (hs : RootSupport w d.1 y.val.val) : U (y.val.val i j) = y := by
    obtain ⟨s,he⟩ := R.surj (hG.line_ray R.toRootLine hw (mats_mem y.property) hy hs)
    apply Subtype.ext
    apply Units.ext
    have hdiv : y.val.val i j / t i j = s := by
      apply (div_eq_iff hij).mpr
      rw [← he,R.u_coord,mul_comm]
    rw [hU,hdiv,he]
  refine ⟨i,j,hw,U,pivot,?_,?_,mono,?_,uniq,hG.root_tangent hw hp mono uniq⟩
  · apply Subtype.ext
    apply Units.ext
    rw [hU,zero_div,R.u_zero]
    rfl
  · intro s v
    apply Subtype.ext
    apply Units.ext
    change (U (s + v)).val.val = (U s).val.val * (U v).val.val
    rw [hU,hU,hU,add_div,R.u_add]
  · intro s a
    rw [hU]
    exact root_diag R.toRootLine _ _

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {n : ℕ} {K B E : Type} [Field K] [Field B] [Field E]
    {S : Set (MvPolynomial (Bi n) ℤ)}

lemma reflect_good {R T : Type} [CommRing R] [CommRing T] (ρ : R →+* T)
    (hi : Function.Injective ρ) (x : ICv.G (Fin n) R) :
    ICv.good S (ICv.mp ρ x) ↔ ICv.good S x := by
  refine ⟨?_, ICv.go ρ⟩
  exact fun hx f hf => hi (by rw [ICv.evmap,hx f hf,map_zero])

lemma const_support [IsAlgClosed K] (ι : K →+* B) {x : (M B n)ˣ} (hx : ICv.good S x) :
    ∃ y : (M K n)ˣ, ICv.good S y ∧ ∀ i j, y.val i j ≠ 0 → x.val i j ≠ 0 := by
  letI := ι.toAlgebra
  let A := Algebra.adjoin K (Set.range (ICv.coord x))
  haveI : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨b,hb⟩ := ICv.lift A x (fun i => Algebra.subset_adjoin (Set.mem_range_self i))
  have ba : ICv.good S b := (reflect_good _ (fun _ _ h => Subtype.ext h) b).mp (hb.symm ▸ hx)
  obtain ⟨φ⟩ := ICv.point K A
  refine ⟨ICv.mp φ b, ICv.go φ ba, fun i j h e => h ?_⟩
  have ei : b.val i j = 0 := by
    apply Subtype.ext
    rw [←hb] at e
    exact e
  change φ (b.val i j) = 0
  rw [ei,map_zero]

lemma const_in_group [IsAlgClosed K] (ι : K →+* B) {G : Subgroup (M B n)ˣ}
    (hg : ∀ x, x ∈ G ↔ ICv.good S x) {x : (M B n)ˣ} (hx : x ∈ G) :
    ∃ y : (M K n)ˣ, ICv.mp ι y ∈ G ∧ ∀ i j, (ICv.mp ι y).val i j ≠ 0 → x.val i j ≠ 0 := by
  obtain ⟨y,hy,hs⟩ := const_support ι ((hg _).mp hx)
  exact ⟨y,(hg _).mpr (ICv.go ι hy),fun i j he => hs i j (fun h => he
    (show ι (y.val i j) = 0 from h ▸ map_zero ι))⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {i j : Fin n} {α : Lattice r} {U : k → G}

lemma integral_model_map (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g : (M k n)ˣ, g ∈ G ↔ ICv.good S g)
    (f : k →+* k) (x : G) : ∃ y : G, ∀ a b, y.val.val a b = f (x.val.val a b) := by
  exact ⟨⟨ICv.mp f x.val,(hS _).mpr (ICv.go f ((hS _).mp x.property))⟩,fun _ _ => rfl⟩

lemma RootParam.map_integral (R : RootParam G w α i j U)
    (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g : (M k n)ˣ, g ∈ G ↔ ICv.good S g)
    (f : k →+* k) (s : k) (a b : Fin n) :
    f ((U s).val.val a b) = (U (f s)).val.val a b := by
  obtain ⟨y,hy⟩ := integral_model_map S hS f (U s)
  have hdiag (a) : y.val.val a a = 1 := by rw [hy,R.diag,map_one]
  have hs : RootSupport w α y.val.val := by
    intro a b hn
    apply R.support s a b
    intro he
    exact hn (by rw [hy,he,map_zero])
  have he := R.unique y hdiag hs
  rw [hy,R.pivot] at he
  rw [he,hy]

lemma RootParam.frob (R : RootParam G w α i j U)
    (p : ℕ) [Fact p.Prime] [CharP k p] (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g : (M k n)ˣ, g ∈ G ↔ ICv.good S g)
    (a b : Fin n) : (U 1).val.val a b ^ p = (U 1).val.val a b := by
  have e := R.map_integral S hS (frobenius k p) 1 a b
  rw [map_one] at e
  exact e

lemma RootParam.conj_grade (R : RootParam G w α i j U) (e : Lattice r)
    (c : kˣ) (s : k) :
    pt (grade w e) c * (U s).val.val * (pt (grade w e) c)⁻¹ =
      (U (((c ^ pairing α e : kˣ) : k) * s)).val.val := by
  ext a b
  rw [WY.Cycle.tor_conj_entry]
  rcases R.mono a b with h | ⟨m,hm,he⟩
  · rw [h,h,mul_zero]
  have ht : grade w e a - grade w e b = pairing α e * (m : ℤ) := by
    change pairing (w a) e - pairing (w b) e = _
    rw [← pairing_sub,hm,pairing_nsmul]
  rw [ht,he s,he (((c ^ pairing α e : kˣ) : k) * s),zpow_mul,zpow_natCast,
    Units.val_pow_eq_pow_val,mul_pow,mul_left_comm]

lemma RootParam.conj_tor (R : RootParam G w α i j U) (z : Fin r → kˣ) (s : k) :
    tor w z * (U s).val.val = (U ((chi z α).val * s)).val.val * tor w z := by
  ext a b
  rw [tor,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rcases R.mono a b with h | ⟨m,hm,he⟩
  · rw [h,h,mul_zero,zero_mul]
  have hc : chi z (w a) = chi z α ^ m * chi z (w b) := by
    rw [show w a = m • α + w b from sub_eq_iff_eq_add.mp hm]
    have hh (t) : (m • α) t = (m : ℤ) * α t := by rw [Pi.smul_apply,nsmul_eq_mul]
    simp only [chi,Pi.add_apply,hh,zpow_add,Finset.prod_mul_distrib]
    rw [← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    rw [mul_comm, zpow_mul,zpow_natCast]
  rw [he s,he ((chi z α).val * s),hc,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow]
  ring

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY
open Polynomial

variable {B E : Type} [Field B] [CommRing E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r} {i j : Fin n}
    {d : Lattice r × Lattice r} {U : B → G}

/-- The pairing with the coroot reads the integer exponent without
any choice of a monomial presentation. -/
def rootDegree (w : Fin n → Lattice r) (d : Lattice r × Lattice r) (a b : Fin n) : ℕ :=
  (pairing (w a - w b) d.2).toNat / 2

lemma rootDegree_eq (hpair : pairing d.1 d.2 = 2) {a b : Fin n}
    {m : ℕ} (hw : w a - w b = m • d.1) : rootDegree w d a b = m := by
  rw [rootDegree,hw,pairing_nsmul,hpair]
  omega

def rootMat (w : Fin n → Lattice r) (d : Lattice r × Lattice r)
    (U : B → G) (ι : B →+* E) (s : E) : M E n :=
  Matrix.of fun a b => ι ((U 1).val.val a b) * s ^ rootDegree w d a b

lemma rootMat_apply (w : Fin n → Lattice r) (d : Lattice r × Lattice r)
    (U : B → G) (ι : B →+* E) (s : E) (a b : Fin n) :
    rootMat w d U ι s a b = ι ((U 1).val.val a b) * s ^ rootDegree w d a b := rfl

lemma rootMat_mem (w : Fin n → Lattice r) (d : Lattice r × Lattice r)
    (U : B → G) (ι : B →+* E) (A : Subring E) {s : E} (hs : s ∈ A)
    (hu : ∀ a b, ι ((U 1).val.val a b) ∈ A) (a b : Fin n) :
    rootMat w d U ι s a b ∈ A := A.mul_mem (hu a b) (A.pow_mem hs _)

lemma RootParam.rootMat_base (R : RootParam G w d.1 i j U)
    (hpair : pairing d.1 d.2 = 2) (s : B) :
    rootMat w d U (RingHom.id B) s = (U s).val.val := by
  ext a b
  rw [rootMat_apply,RingHom.id_apply]
  rcases R.mono a b with hz | ⟨m,hm,he⟩
  · rw [hz,hz,zero_mul]
  · rw [rootDegree_eq hpair hm,he s]

lemma rootMat_eval (w : Fin n → Lattice r) (d : Lattice r × Lattice r)
    (U : B → G) (ι : B →+* E) (φ : B[X] →+* E) (hφ : ∀ c, φ (C c) = ι c)
    (t : B[X]) :
    φ.mapMatrix (rootMat w d U C t) = rootMat w d U ι (φ t) := by
  ext a b
  change φ (rootMat w d U C t a b) = _
  rw [rootMat_apply,rootMat_apply,map_mul,map_pow,hφ]

lemma eval_matrix_ext [Infinite B] {Y Z : M B[X] n}
    (he : ∀ s : B, (evalRingHom s).mapMatrix Y = (evalRingHom s).mapMatrix Z) :
    Y = Z := by
  apply Matrix.ext
  intro a b
  apply Polynomial.funext
  intro s
  exact congrArg (fun x : M B n => x a b) (he s)

theorem RootParam.root_polynomial [Infinite B] (R : RootParam G w d.1 i j U)
    (hpair : pairing d.1 d.2 = 2)
    (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g) :
    ∃ F : (M B[X] n)ˣ, ICv.good S F ∧
       F.val = rootMat w d U C X ∧ F.inv = rootMat w d U C (-X) := by
  let Y := rootMat w d U (C : B →+* B[X]) X
  let Z := rootMat w d U (C : B →+* B[X]) (-X)
  have hC (s c : B) : evalRingHom s (C c) = RingHom.id B c := by simp
  have hy (s : B) : (evalRingHom s).mapMatrix Y = (U s).val.val := by
    unfold Y
    rw [rootMat_eval w d U (RingHom.id B) _ (hC s),R.rootMat_base hpair]
    simp
  have hz (s : B) : (evalRingHom s).mapMatrix Z = (U s).val.inv := by
    unfold Z
    rw [rootMat_eval w d U (RingHom.id B) _ (hC s),map_neg,R.rootMat_base hpair]
    rw [show evalRingHom s (X : B[X]) = s by simp,← R.inv]
    rfl
  have h1 : Y*Z = 1 := by
    apply eval_matrix_ext
    intro s
    rw [map_mul,map_one,hy,hz,(U s).val.val_inv]
  have h2 : Z*Y = 1 := by
    apply eval_matrix_ext
    intro s
    rw [map_mul,map_one,hy,hz,(U s).val.inv_val]
  let F : (M B[X] n)ˣ := ⟨Y,Z,h1,h2⟩
  refine ⟨F,?_,rfl,rfl⟩
  intro P hp
  apply Polynomial.funext
  intro s
  have hF : ICv.mp (evalRingHom s) F = (U s).val := Units.ext (hy s)
  change evalRingHom s (ICv.ev F P) = evalRingHom s 0
  rw [ICv.evmap,hF,map_zero]
  exact (hS _).mp (U s).property P hp

theorem RootParam.root_eval [Infinite B] (R : RootParam G w d.1 i j U)
    (hpair : pairing d.1 d.2 = 2)
    (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (ι : B →+* E) (s : E) :
    ∃ g : (M E n)ˣ, ICv.good S g ∧
      g.val = rootMat w d U ι s ∧ g.inv = rootMat w d U ι (-s) := by
  obtain ⟨F,hF,hy,hz⟩ := R.root_polynomial hpair S hS
  let φ := eval₂RingHom ι s
  have hC (a : B) : φ (C a) = ι a := by simp [φ]
  have hX : φ X = s := by simp [φ]
  refine ⟨ICv.mp φ F,ICv.go φ hF,?_,?_⟩
  · change φ.mapMatrix F.val = _
    rw [hy,rootMat_eval w d U ι φ hC,hX]
  · change φ.mapMatrix F.inv = _
    rw [hz,rootMat_eval w d U ι φ hC,map_neg,hX]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {B E : Type} [Field B] [CommRing E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r} {i j : Fin n}
    {d : Lattice r × Lattice r} {U : B → G}

lemma rootMat_first (hpair : pairing d.1 d.2 = 2)
    (U : B → G) (ι : B →+* E) (s : E) {a b : Fin n} (hw : w a - w b = d.1) :
    rootMat w d U ι s a b = ι ((U 1).val.val a b) * s := by
  have h1 : w a - w b = (1 : ℕ) • d.1 := by rw [one_smul,hw]
  rw [rootMat_apply,rootDegree_eq hpair h1,pow_one]

lemma RootParam.rootMat_diag (R : RootParam G w d.1 i j U) (ι : B →+* E) (s : E) (a : Fin n) :
    rootMat w d U ι s a a = 1 := by
  have hz : rootDegree w d a a = 0 := by simp [rootDegree,pairing]
  rw [rootMat_apply,hz,pow_zero,R.diag,map_one,mul_one]

lemma RootParam.rootMat_weight (R : RootParam G w d.1 i j U)
    (hpair : pairing d.1 d.2 = 2)
    {ι : B →+* E} {s : E} {a b : Fin n} (hab : a ≠ b)
    (hne : rootMat w d U ι s a b ≠ 0) :
    0 < rootDegree w d a b ∧ w a - w b = rootDegree w d a b • d.1 := by
  have h1 : (U 1).val.val a b ≠ 0 := by
    intro hz
    exact hne (by rw [rootMat_apply,hz,map_zero,zero_mul])
  obtain ⟨m,hm⟩ := R.support 1 a b h1
  have em := rootDegree_eq hpair hm
  refine ⟨?_,by rw [em]; exact hm⟩
  by_contra! h0
  have hz : rootDegree w d a b = 0 := by omega
  have he := congrArg (fun T : M B n => T a b) (R.rootMat_base hpair 0)
  change rootMat w d U (RingHom.id B) 0 a b = (U 0).val.val a b at he
  rw [rootMat_apply,hz,pow_zero,mul_one,RingHom.id_apply,R.zero] at he
  exact h1 (he.trans (Matrix.one_apply_ne hab))

theorem RootParam.extend [Infinite B] (R : RootParam G w d.1 i j U)
    (hpair : pairing d.1 d.2 = 2) (hw : w i - w j = d.1)
    (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (ι : B →+* E) (s : E) :
    ∃ g : (M E n)ˣ, ICv.good S g ∧ g.val = rootMat w d U ι s ∧
      g.inv = rootMat w d U ι (-s) ∧ g.val i j = s ∧ (∀ a, g.val a a = 1) ∧
      (∀ a b, a ≠ b → g.val a b ≠ 0 → ∃ m : ℕ, 0 < m ∧ w a - w b = m • d.1) ∧
      ∀ a b, w a - w b = d.1 → g.val a b = ι ((U 1).val.val a b) * s := by
  obtain ⟨g,hg,hv,hi⟩ := R.root_eval hpair S hS ι s
  refine ⟨g,hg,hv,hi,?_,?_,?_,?_⟩
  · rw [hv,rootMat_first hpair U ι s hw,R.pivot,map_one,one_mul]
  · rw [hv]
    exact R.rootMat_diag ι s
  · rw [hv]
    intro a b hab hn
    exact ⟨_,R.rootMat_weight hpair hab hn⟩
  · rw [hv]
    exact fun _ _ => rootMat_first hpair U ι s

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WC
open Polynomial

variable {B : Type} [Field B] [IsAlgClosed B] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {m : ℤ}
    {i j : Fin n} {x : (M B n)ˣ}

/-- The coefficient of the first possible positive power in a conjugated
unipotent curve is a tangent vector. This also works if the coefficient
happens to vanish. -/
lemma model.high_lie (hG : model G w D) (h : Lattice r) (hm : 0 < m)
    (hx : x ∈ G) (high : WN.High (grade w h) m (x.val - 1)) :
    ∃ Y, WG.lie (mats G) Y ∧ ∀ a b, grade w h a - grade w h b = m → Y a b = x.val a b := by
  let v := -(grade w h)
  have h1 : WN.High (grade w h) 1 (x.val - 1) := fun i j hij => high i j (by omega)
  have hl : WN.Lower v x.val := negLower.mpr h1
  have hv : co (mats G) v := (group G).co_neg (hG.grade_co h)
  let y : M B n := Matrix.of fun a b => if v b - v a = m then x.val a b else 0
  refine ⟨y,?_,?_⟩
  · apply lie_at_order (curve_point (group G) hv (mats_mem hx) hl)
      (show 0 < m.toNat by omega)
    apply eq_jet.mpr
    intro a b l hlt
    simp only [WN.curve,WG.line,Matrix.of_apply,Matrix.map_apply,map_add,map_mul,
      expand_C,expand_X,y]
    by_cases hab : a = b
    · subst b
      simp [hl a a le_rfl,hm.ne]
    rw [Matrix.one_apply_ne hab,map_zero,zero_add]
    by_cases he : v b - v a = m
    · rw [ite_eq_left he,he]
    rw [ite_eq_right he,map_zero,zero_mul,coeff_zero,coeff_C_mul_X_pow]
    by_cases hlow : v b - v a < m
    · have hz := high a b (by simp only [v,Pi.neg_apply] at hlow; omega)
      rw [Matrix.sub_apply,Matrix.one_apply_ne hab,sub_zero] at hz
      simp [hz]
    exact ite_eq_right (by omega)
  · intro a b he
    have he' : v b - v a = m := by simp only [v,Pi.neg_apply]; omega
    exact ite_eq_left he'

lemma model.weight_component (hG : model G w D) {Y : M B n} (hl : WG.lie (mats G) Y)
    (i j : Fin n) :
    ∃ Z, WG.lie (mats G) Z ∧
      (∀ a b, Z a b ≠ 0 → w a - w b = w i - w j) ∧
      ∀ a b, w a - w b = w i - w j → Z a b = Y a b := by
  obtain ⟨F,hf,ha,h0,he⟩ := project_line (group G) hl (WG.wt i j)
  refine ⟨_,of_jet2 (group G) hf h0,?_,?_⟩
  · intro a b hn
    have fit : fits (mats G) (WG.wt i j) 1 a b :=
      Classical.byContradiction fun h => hn (ha 1 (by decide) a b h)
    funext t
    have e := fit _ (hG.coord_co t)
    simpa only [WG.wt,Nat.cast_one,mul_one,Pi.sub_apply] using e
  · intro a b hab
    apply he a b
    intro v hv
    obtain ⟨e,rfl⟩ := hG.coordinates v hv
    simp only [WG.wt,Nat.cast_one,mul_one,grade]
    rw [← pairing_sub,← pairing_sub,hab]

lemma model.high_root_base (hG : model G w D) (h : Lattice r) (hm : 0 < m)
    (hx : x ∈ G) (high : WN.High (grade w h) m (x.val - 1))
    (he : grade w h i - grade w h j = m) (hne : x.val i j ≠ 0) :
    ∃ b, (w i - w j,b) ∈ D := by
  obtain ⟨Y,hY,hy⟩ := hG.high_lie h hm hx high
  have hij : i ≠ j := by intro e; rw [e,sub_self] at he; omega
  exact hG.root_of_entry hY hij (by rw [hy i j he]; exact hne)

lemma model.high_entry_base (hG : model G w D) (h : Lattice r) (hm : 0 < m)
    (hx : x ∈ G) (high : WN.High (grade w h) m (x.val - 1))
    (he : grade w h i - grade w h j = m)
    {d : Lattice r × Lattice r} {a b : Fin n} {U : B → G}
    (hw : w a - w b = d.1) (R : RootParam G w d.1 a b U)
    (hw' : w i - w j = d.1) :
    x.val i j = x.val a b * (U 1).val.val i j := by
  obtain ⟨Y,hY,hy⟩ := hG.high_lie h hm hx high
  obtain ⟨Z,hZ,hz,hentry⟩ := hG.weight_component hY i j
  have hab : w a - w b = w i - w j := hw.trans hw'.symm
  have hp : grade w h a - grade w h b = m := by
    unfold grade
    rw [← pairing_sub,hab,pairing_sub]
    exact he
  have hmain := R.tangent Z hZ (fun s t hn => (hz s t hn).trans hw') i j
  rw [ite_eq_left hw',hentry i j rfl,hentry a b hab,hy i j he,hy a b hp] at hmain
  exact hmain

end SatakeData
end
end

section
noncomputable section
namespace SatakeData

lemma alg_specialization (B A : Type) [Field B] [IsAlgClosed B] [CommRing A]
    [Nontrivial A] [Algebra B A] [Algebra.FiniteType B A] :
    ∃ ψ : A →+* B, ∀ c, ψ (algebraMap B A c) = c := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  letI := finite_of_finite_type_of_isJacobsonRing B (A ⧸ I)
  let φ : (A ⧸ I) →ₐ[B] B := IsAlgClosed.lift
  exact ⟨φ.toRingHom.comp (Ideal.Quotient.mk I),fun c => φ.commutes c⟩

open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {B E : Type} [Field B] [IsAlgClosed B] [Field E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {m : ℤ}
    {i j a b : Fin n} {x : (M E n)ˣ}

lemma map_identity_entry {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    (i j : Fin n) : f ((1 : M R n) i j) = (1 : M T n) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

/-- An entry relation on the high locus persists on every extension.
Specialize the entries and their inverses together with the inverse of a
putatively nonzero residual, so specialization cannot erase the failure. -/
lemma high_relation_transfer (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g, g ∈ G ↔ ICv.good S g) (ι : B →+* E)
    {v : Fin n → ℤ} (hx : ICv.good S x) (high : WN.High v m (x.val - 1))
    (i j a b : Fin n) (c : B)
    (hrel : ∀ y ∈ G, WN.High v m (y.val - 1) → y.val i j = y.val a b * c) :
    x.val i j = x.val a b * ι c := by
  by_contra hne
  letI := ι.toAlgebra
  let t := x.val i j - x.val a b * ι c
  let D₀ := insert t⁻¹ (Set.range (ICv.coord x))
  let A := Algebra.adjoin B D₀
  haveI : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  let η := A.val.toRingHom
  have inj : Function.Injective η := fun _ _ h => Subtype.ext h
  obtain ⟨y,hy⟩ := ICv.lift A x (fun p => Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Set.mem_range_self p)))
  have hgood : ICv.good S y := (reflect_good η inj y).mp (hy.symm ▸ hx)
  have hval (s u : Fin n) : η (y.val s u) = x.val s u :=
    congrArg (fun g : (M E n)ˣ => g.val s u) hy
  obtain ⟨ψ,hψ⟩ := alg_specialization B A
  let z := ICv.mp ψ y
  have hz : z ∈ G := (hS z).mpr (ICv.go ψ hgood)
  have hh : WN.High v m (z.val - 1) := by
    intro s u hsu
    have hh' := high s u hsu
    rw [Matrix.sub_apply,sub_eq_zero] at hh' ⊢
    have hy' : y.val s u = (1 : M A n) s u := by
      apply inj
      rw [hval,map_identity_entry,hh']
    change ψ (y.val s u) = _
    rw [hy',map_identity_entry]
  let d : A := y.val i j - y.val a b * algebraMap B A c
  let e : A := ⟨t⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hd : η d = t := by
    unfold d
    rw [map_sub,map_mul,hval,hval]
    rfl
  have hde : d * e = 1 := by
    apply inj
    rw [map_mul,map_one,hd]
    exact mul_inv_cancel₀ (show t ≠ 0 from sub_ne_zero.mpr hne)
  have hp : ψ d = 0 := by
    have hc : ψ (algebraMap B A c) = c := hψ c
    unfold d
    rw [map_sub,map_mul,hc,sub_eq_zero]
    exact hrel z hz hh
  have he := congrArg ψ hde
  rw [map_mul,hp,zero_mul,map_one] at he
  exact zero_ne_one he

theorem model.high_root (hG : model G w D) (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g, g ∈ G ↔ ICv.good S g) (ι : B →+* E)
    (h : Lattice r) (hm : 0 < m)
    (hx : ICv.good S x) (high : WN.High (grade w h) m (x.val - 1))
    (he : grade w h i - grade w h j = m) (hne : x.val i j ≠ 0) :
    ∃ b, (w i - w j,b) ∈ D := by
  by_contra hn
  have eq := high_relation_transfer S hS ι hx high i j i j 0 (fun y hy hhigh => by
    rw [mul_zero]
    exact Classical.byContradiction fun hne => hn (hG.high_root_base h hm hy hhigh he hne))
  rw [map_zero,mul_zero] at eq
  exact hne eq

theorem model.high_entry (hG : model G w D) (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g, g ∈ G ↔ ICv.good S g) (ι : B →+* E)
    (h : Lattice r) (hm : 0 < m)
    (hx : ICv.good S x) (high : WN.High (grade w h) m (x.val - 1))
    (he : grade w h i - grade w h j = m)
    {d : Lattice r × Lattice r} {U : B → G} (_hd : d ∈ D)
    (hw : w a - w b = d.1) (R : RootParam G w d.1 a b U)
    (hw' : w i - w j = d.1) :
    x.val i j = x.val a b * ι ((U 1).val.val i j) :=
  high_relation_transfer S hS ι hx high i j a b _ (fun _ hy hhigh =>
    hG.high_entry_base h hm hy hhigh he hw R hw')

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open Module Matrix
namespace Descent
variable {K : Type} [Field K] [IsAlgClosed K] {J : Type} [Fintype J] [DecidableEq J]
theorem fixed_basis (F : (J → K) →+ (J → K)) {q : ℕ} (hq : 1 < q)
    (hf : ∀ (a : K) x, F (a • x) = (a ^ q) • F x) (hi : Function.Injective F) :
    ∃ P : (Matrix J J K)ˣ, ∀ j, F (P.val.col j) = P.val.col j := by
  let e := AddEquiv.ofBijective F ⟨hi, GD.semi_surj q hq F hf hi⟩
  have hs : Submodule.span K {x | F x = x} = ⊤ := DGL.lang q hq e hf
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent K {x | F x = x}
  have hsp : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → (J → K))) := by
    rw [Subtype.range_coe,sp,hs]
  let b : Basis s K (J → K) := Basis.mk li hsp
  let d := Pi.basisFun K J
  let β := b.reindex (b.indexEquiv d)
  let P : (Matrix J J K)ˣ := ⟨d.toMatrix β,β.toMatrix d,
    d.toMatrix_mul_toMatrix_flip β,β.toMatrix_mul_toMatrix_flip d⟩
  refine ⟨P,fun j => ?_⟩
  have ep : P.val.col j = β j := by
    funext i
    change d.toMatrix β i j = _
    rw [Basis.toMatrix_apply,Pi.basisFun_repr]
  rw [ep,show β j = b ((b.indexEquiv d).symm j) from Basis.reindex_apply _ _ _]
  have hb (i : s) : b i = i.val := Basis.mk_apply li hsp i
  rw [hb]
  exact sub ((b.indexEquiv d).symm j).property

end Descent
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
namespace Descent
open LiuWeyl LiuWeyl.WG LiuWeyl.WY Matrix
variable {K E A : Type} [Field K] [Field E] [Field A] {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

structure Frame (K J : Type) [Field K] [Fintype J] [DecidableEq J] (n : ℕ) where
  b : Matrix (IX n) J K
  c : Matrix J (IX n) K
  left : c * b = 1

def fold (x : IX n → E) : M E n := Matrix.of (fun i j => x (i,j))

lemma coords_inj : Function.Injective (coords (R := E) (n := n)) :=
  fun _ _ h => Matrix.ext fun i j => congrFun h (i,j)

def sem (σ : Equiv.Perm (Fin n)) (f : E →+* E) (x : M E n) : M E n :=
  Matrix.of fun i j => f (x (σ.symm i) (σ.symm j))

lemma sem_inj (σ : Equiv.Perm (Fin n)) (f : E →+* E) :
    Function.Injective (sem σ f) := by
  intro a b he
  ext i j
  apply f.injective
  have hh := congrArg (fun m : M E n => m (σ i) (σ j)) he
  simpa only [sem,Matrix.of_apply,Equiv.symm_apply_apply] using hh

namespace Frame
variable (P : Frame K J n) (ι : K →+* E)
def encode (v : J → E) : M E n := fold ((P.b.map ι).mulVec v)
def decode (x : M E n) : J → E := (P.c.map ι).mulVec (coords x)
def fits (x : M E n) : Prop := P.encode ι (P.decode ι x) = x

lemma read (v : J → E) : P.decode ι (P.encode ι v) = v := by
  change (P.c.map ι).mulVec ((P.b.map ι).mulVec v) = v
  rw [mulVec_mulVec,← Matrix.map_mul,P.left,Matrix.map_one _ (map_zero ι) (map_one ι),one_mulVec]

lemma inj : Function.Injective (P.encode ι) := Function.LeftInverse.injective (P.read ι)

lemma fits_encode (v : J → E) : P.fits ι (P.encode ι v) := by
  unfold fits
  rw [read]

lemma fits_iff (x : M E n) : P.fits ι x ↔ ∃ v, P.encode ι v = x := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨v,rfl⟩
  exact P.fits_encode ι _

lemma enc_add (v w : J → E) : P.encode ι (v + w) = P.encode ι v + P.encode ι w := by
  rw [encode,Matrix.mulVec_add];rfl

lemma enc_sub (v w : J → E) : P.encode ι (v - w) = P.encode ι v - P.encode ι w := by
  rw [encode,Matrix.mulVec_sub];rfl

lemma enc_smul (a : E) (v : J → E) : P.encode ι (a • v) = a • P.encode ι v := by
  rw [encode,Matrix.mulVec_smul];rfl

lemma enc_zero : P.encode ι 0 = 0 := by
  rw [encode,Matrix.mulVec_zero];rfl

lemma dec_add (x y : M E n) : P.decode ι (x + y) = P.decode ι x + P.decode ι y := by
  exact Matrix.mulVec_add _ (coords x) (coords y)

lemma dec_sub (x y : M E n) : P.decode ι (x - y) = P.decode ι x - P.decode ι y := by
  exact Matrix.mulVec_sub _ (coords x) (coords y)

lemma dec_smul (a : E) (x : M E n) : P.decode ι (a • x) = a • P.decode ι x := by
  exact Matrix.mulVec_smul _ a (coords x)

lemma enc_mem (R : Subring E) (hR : ∀ z, ι z ∈ R) {v : J → E} (hv : ∀ j, v j ∈ R)
    (a b : Fin n) : P.encode ι v a b ∈ R := by
  change (∑ j, ι (P.b (a,b) j) * v j) ∈ R
  exact sum_mem (fun j _ => R.mul_mem (hR (P.b (a,b) j)) (hv j))

lemma dec_mem (R : Subring E) (hR : ∀ z, ι z ∈ R) {x : M E n} (hx : ∀ i j, x i j ∈ R)
    (a : J) : P.decode ι x a ∈ R := by
  change (∑ ij, ι (P.c a ij) * x ij.1 ij.2) ∈ R
  exact sum_mem (fun ij _ => R.mul_mem (hR (P.c a ij)) (hx ij.1 ij.2))

def changeBasis (Q : (Matrix J J K)ˣ) : Frame K J n where
  b := P.b * Q.val
  c := Q.inv * P.c
  left := by rw [Matrix.mul_assoc,← Matrix.mul_assoc P.c,P.left,Matrix.one_mul,Q.inv_val]

lemma change_fits (Q : (Matrix J J K)ˣ) (x : M E n) :
    (P.changeBasis Q).fits ι x ↔ P.fits ι x := by
  have e : (P.changeBasis Q).b * (P.changeBasis Q).c = P.b * P.c := by
    change P.b * Q.val * (Q.inv * P.c) = _
    rw [←Matrix.mul_assoc,Matrix.mul_assoc P.b Q.val,Q.val_inv,Matrix.mul_one]
  unfold fits encode decode
  rw [mulVec_mulVec,←Matrix.map_mul,e,mulVec_mulVec,←Matrix.map_mul]

end Frame
end Descent
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

lemma tor_pow_nat (w : Fin n → Lattice r) (t : Fin r → kˣ) (m : ℕ) :
    tor w t ^ m = tor w (fun i => t i ^ m) := by
  rw [tor,tor,Matrix.diagonal_pow]
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.pow_apply,← Units.val_pow_eq_pow_val]
  apply congrArg Units.val
  rw [chi,chi,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]

lemma model.tor_divisible [IsAlgClosed k] (h : model G w D)
    {x : (M k n)ˣ} (hx : x ∈ torGroup G) {m : ℕ} (hm : 0 < m) :
    ∃ a ∈ torGroup G, a ^ m = x := by
  change T (mats G) x.val at hx
  obtain ⟨t,he⟩ := h.diag_of_comm hx.1 (fun z => comm_diag hx.2 (tor_diag w z))
  choose b hb using fun i => unit_root (show 0 < (m : ℤ) by omega) (t i)
  obtain ⟨a,ha,ea⟩ := h.2.2.2.2.1 b
  refine ⟨a,show T (mats G) a.val from ⟨mats_mem ha,ea.symm ▸ tor_diag w b⟩,?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,ea,he,tor_pow_nat]
  simp only [zpow_natCast] at hb
  rw [funext hb]

def twistMap (σ : Equiv.Perm (Fin n)) (f : k →+* k) : (M k n)ˣ →* (M k n)ˣ :=
  (Units.map (Matrix.reindexRingEquiv k σ).toMonoidHom).comp (ICv.mp f)

lemma twist_entry (σ : Equiv.Perm (Fin n)) (f : k →+* k) (x : (M k n)ˣ) (i j : Fin n) :
    (twistMap σ f x).val i j = f (x.val (σ.symm i) (σ.symm j)) := rfl

lemma twist_iter (σ : Equiv.Perm (Fin n)) (f : k →+* k)
    {q : ℕ} (hf : ∀ z, f z = z ^ q) (x : (M k n)ˣ) (m : ℕ) (i j : Fin n) :
    ((twistMap σ f)^[m] x).val i j =
      x.val ((σ.symm ^ m) i) ((σ.symm ^ m) j) ^ (q ^ m) := by
  induction m generalizing i j with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',twist_entry,hf,ih,pow_succ q,pow_mul,pow_succ σ.symm]
    rfl

lemma twist_cycle (σ : Equiv.Perm (Fin n)) (f : k →+* k)
    {q : ℕ} (hf : ∀ z, f z = z ^ q) (hq : 1 < q) {x : (M k n)ˣ} (hx : diag x.val) :
    (twistMap σ f)^[orderOf σ.symm] x = x ^ (q ^ orderOf σ.symm) := by
  apply Units.ext
  ext i j
  rw [twist_iter σ f hf,pow_orderOf_eq_one,Units.val_pow_eq_pow_val,diag_eq hx,Matrix.diagonal_pow]
  by_cases e : i = j
  · subst j
    simp
  · simp [e,show q ≠ 0 by omega]

lemma accum_lang {U : Type} [Group U] (T : Subgroup U)
    (F : U →* U) (hs : ∀ x ∈ T, F x ∈ T) {a : U} (ha : a ∈ T) (m : ℕ) :
    ∃ b ∈ T, a * F b = b * F^[m] a := by
  induction m with
  | zero => exact ⟨1,T.one_mem,by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,e⟩ := ih
    refine ⟨a * F b,T.mul_mem ha (hs b hb),?_⟩
    rw [e,map_mul,Function.iterate_succ_apply',←mul_assoc,e]

theorem model.langT [IsAlgClosed k] (h : model G w D)
    (σ : Equiv.Perm (Fin n)) (f : k →+* k) {q : ℕ} (hq : 1 < q)
    (hf : ∀ z, f z = z ^ q) (hs : ∀ x ∈ torGroup G, twistMap σ f x ∈ torGroup G)
    {c : (M k n)ˣ} (hc : c ∈ torGroup G) :
    ∃ b ∈ torGroup G, twistMap σ f b = b * c := by
  let m := orderOf σ.symm
  have hm : 1 < q ^ m := Nat.one_lt_pow (orderOf_pos σ.symm).ne' hq
  obtain ⟨a,ha,he⟩ := h.tor_divisible hc (show 0 < q ^ m - 1 by omega)
  obtain ⟨b,hb,eb⟩ := accum_lang (torGroup G) _ hs ha m
  have e : (twistMap σ f)^[m] a = a * c := by
    rw [twist_cycle σ f hf hq (show T (mats G) a.val from ha).2,← he,← pow_succ']
    rw [Nat.sub_add_cancel hm.le]
  have comm : b * a = a * b := by
    apply Units.ext
    exact comm_diag (show T (mats G) _ from hb).2 (show T (mats G) _ from ha).2
  rw [e,← mul_assoc,comm,mul_assoc] at eb
  exact ⟨b,hb,mul_left_cancel eb⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeLeading
variable {k l K : Type} [Field k] [Field l] [Field K] {n r : ℕ}
    {G : Subgroup (M k n)ˣ} {L : Subgroup (M l n)ˣ}
    {w u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {S : Set (MvPolynomial (Bi n) ℤ)}

lemma power_const [IsAlgClosed K] (ι : K →+* k) {x : k} {m : ℕ}
    (hm : 1 < m) (hx : x ^ m = x) : x ∈ Set.range ι := by
  letI := ι.toAlgebra
  have ha : IsAlgebraic K x := ⟨_,Polynomial.X_pow_sub_X_ne_zero hm, by simp [hx]⟩
  have hfin : Finite ({x} : Set k) := Set.finite_singleton x
  haveI : FiniteDimensional K (IntermediateField.adjoin K ({x} : Set k)) :=
    IntermediateField.finiteDimensional_adjoin (fun a h => (Set.mem_singleton_iff.mp h).symm ▸
      ha.isIntegral)
  have hx' := IntermediateField.subset_adjoin K ({x} : Set k) (Set.mem_singleton x)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin K ({x} : Set k))] at hx'
  exact IntermediateField.mem_bot.mp hx'

lemma twist_const [IsAlgClosed K] (ι : K →+* k) (σ : Equiv.Perm (Fin n)) (f : k →+* k)
    {q : ℕ} (hq : 1 < q) (hf : ∀ z, f z = z ^ q) {x : (M k n)ˣ}
    (hx : twistMap σ f x = x) (i j : Fin n) : x.val i j ∈ Set.range ι := by
  have e := twist_iter σ f hf x (orderOf σ.symm) i j
  rw [Function.iterate_fixed hx, pow_orderOf_eq_one] at e
  exact power_const ι (Nat.one_lt_pow (orderOf_pos σ.symm).ne' hq) e.symm

lemma twist_stable (hg : ∀ x, x ∈ G ↔ ICv.good S x) (σ : Equiv.Perm (Fin n))
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    (f : k →+* k) (x : (M k n)ˣ) (hx : x ∈ G) : twistMap σ f x ∈ G := by
  obtain ⟨y,hy,e⟩ := hs (ICv.mp f x) ((hg _).mpr (ICv.go f ((hg _).mp hx)))
  suffices twistMap σ f x = y from this.symm ▸ hy
  apply Units.ext
  ext i j
  have h := (e (σ.symm i) (σ.symm j)).symm
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h

lemma tor_stable (σ : Equiv.Perm (Fin n)) (f : k →+* k)
    (hs : ∀ x ∈ G, twistMap σ f x ∈ G) :
    ∀ x ∈ torGroup G, twistMap σ f x ∈ torGroup G := by
  intro x hx
  refine show T (mats G) _ from ⟨mats_mem (hs x (torGroup_le G hx)),?_⟩
  intro i j hij
  rw [twist_entry,(show T (mats G) _ from hx).2 _ _ (fun e => hij (σ.symm.injective e)),map_zero]

theorem rational_match [IsAlgClosed k] [IsAlgClosed l]
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hg : ∀ x, x ∈ G ↔ ICv.good S x)
    (σ τ : Equiv.Perm (Fin n))
    (hp : ∀ i j, pairing (w (σ i)) (u (τ j)) = pairing (w i) (u j))
    (hs : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ i) (σ j) = x.val i j)
    {x : (M l n)ˣ} (hx : x ∈ L) (hxn : x ∈ Subgroup.normalizer (torGroup L))
    {z z' : Fin r → lˣ} (he : tor u z' = x.val * tor u z * rot τ x.inv)
    (f : k →+* k) {q : ℕ} (hq : 1 < q) (hf : ∀ z, f z = z ^ q) :
    ∃ y ∈ G, y ∈ Subgroup.normalizer (torGroup G) ∧ twistMap σ f y = y ∧
      ∀ i j a b, y.val i a ≠ 0 → x.val j b ≠ 0 → pairing (w a) (u b) = pairing (w i) (u j) := by
  obtain ⟨y,hy,hyn,hm⟩ := hG.match_normal hL hx hxn
  have st := twist_stable hg σ hs f
  have hc := match_twisted_tor hG hL σ τ hp hx he hy (st y hy) hm (by
    intro i j hh e
    apply hh
    rw [twist_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply,e,map_zero])
  obtain ⟨b,hb,eb⟩ := hG.langT σ f hq hf (tor_stable σ f st) hc
  have hb' := (torGroup G).inv_mem hb
  refine ⟨y*b⁻¹,G.mul_mem hy (torGroup_le _ hb'),
    (Subgroup.normalizer _).mul_mem hyn (Subgroup.le_normalizer hb'),?_,?_⟩
  · rw [map_mul,map_inv,eb,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,
      one_mul]
  · intro i j a d hia hjd
    refine hm i j a d (fun e => hia ?_) hjd
    rw [Units.val_mul,diag_eq (show T (mats G) _ from hb').2,Matrix.mul_diagonal,e,zero_mul]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {b : Lattice r} {m : ℤ} {ι : K →+* B}

abbrev HeightRoots (D : Finset (Lattice r × Lattice r)) (b : Lattice r) (m : ℤ) :=
  ↥(D.filter fun d => pairing d.1 b = m)

lemma height_mem (d : HeightRoots D b m) : d.val ∈ D := (Finset.mem_filter.mp d.property).1
lemma height_eq (d : HeightRoots D b m) : pairing d.val.1 b = m :=
  (Finset.mem_filter.mp d.property).2

/-- One pivot and one normalized root homomorphism for each root at this
level. The entire coefficient matrix at parameter one descends to K. -/
structure RootLayer (G : Subgroup (M B n)ˣ) (w : Fin n → Lattice r)
    (D : Finset (Lattice r × Lattice r)) (b : Lattice r) (m : ℤ) (ι : K →+* B) where
  row : HeightRoots D b m → Fin n
  col : HeightRoots D b m → Fin n
  U : HeightRoots D b m → B → G
  coef : HeightRoots D b m → Fin n → Fin n → K
  weight : ∀ d, w (row d) - w (col d) = d.val.1
  param : ∀ d, RootParam G w d.val.1 (row d) (col d) (U d)
  coef_eq : ∀ d i j, ι (coef d i j) = (U d 1).val.val i j

theorem model.root_layer [IsAlgClosed B] [IsAlgClosed K] (hG : model G w D)
    (p : ℕ) [Fact p.Prime] [CharP B p]
    (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (ι : K →+* B) (b : Lattice r) (m : ℤ) : Nonempty (RootLayer G w D b m ι) := by
  choose row col hrc using fun d : HeightRoots D b m => hG.root_param (height_mem d)
  choose U hU using fun d => (hrc d).2
  have hcoef (d : HeightRoots D b m) (i j : Fin n) :
      ∃ c : K, ι c = (U d 1).val.val i j :=
    power_const ι (Fact.out : p.Prime).one_lt ((hU d).frob p S hS i j)
  choose c hc using hcoef
  exact ⟨⟨row,col,U,c,fun d => (hrc d).1,hU,hc⟩⟩

namespace RootLayer
variable (R : RootLayer G w D b m ι)

def column (d : HeightRoots D b m) (i j : Fin n) : K :=
  if w i - w j = d.val.1 then R.coef d i j else 0

variable [IsAlgClosed B] (hG : model G w D)

include hG in
lemma index_eq {d e : HeightRoots D b m} (he : d.val.1 = e.val.1) : d = e := by
  have hd : (d.val.1,d.val.2) ∈ D := height_mem d
  have he' : (d.val.1,e.val.2) ∈ D := by rw [he]; exact height_mem e
  exact Subtype.ext (Prod.ext he (hG.coroot_unique hd he'))

include hG in
lemma pivot_column (d e : HeightRoots D b m) :
    R.column e (R.row d) (R.col d) = if d = e then 1 else 0 := by
  rw [column,R.weight]
  by_cases h : d = e
  · subst e
    rw [ite_eq_left rfl,ite_eq_left rfl]
    apply ι.injective
    rw [R.coef_eq,(R.param d).pivot,map_one]
  · rw [ite_eq_right (fun he => h (index_eq hG he)),ite_eq_right h]

def frame (R : RootLayer G w D b m ι) (hG : model G w D) : Descent.Frame K (HeightRoots D b m) n where
  b := Matrix.of fun a d => R.column d a.1 a.2
  c := Matrix.of fun d a => if a = (R.row d,R.col d) then 1 else 0
  left := by
    ext d e
    rw [Matrix.mul_apply,Finset.sum_eq_single (R.row d,R.col d)]
    · simp only [Matrix.of_apply,ite_true,one_mul]
      rw [R.pivot_column hG,Matrix.one_apply]
    · intro a _ hne
      simp only [Matrix.of_apply,ite_eq_right hne,zero_mul]
    · simp

lemma encode_entry (j : B →+* E) (t : HeightRoots D b m → E)
    (i l : Fin n) (d : HeightRoots D b m) (hw : w i - w l = d.val.1) :
    (R.frame hG).encode (j.comp ι) t i l = t d * j ((R.U d 1).val.val i l) := by
  change (∑ e, (j.comp ι) (R.column e i l) * t e) = _
  rw [Finset.sum_eq_single d]
  · rw [column,ite_eq_left hw,RingHom.comp_apply,R.coef_eq,mul_comm]
  · intro e _ hne
    have hh : w i - w l ≠ e.val.1 := fun h => hne (index_eq hG (h.symm.trans hw))
    rw [column,ite_eq_right hh,map_zero,zero_mul]
  · simp

lemma encode_absent (j : B →+* E) (t : HeightRoots D b m → E)
    (i l : Fin n) (hw : ∀ d : HeightRoots D b m, w i - w l ≠ d.val.1) :
    (R.frame hG).encode (j.comp ι) t i l = 0 := by
  change (∑ e, (j.comp ι) (R.column e i l) * t e) = _
  exact Finset.sum_eq_zero fun e _ => by rw [column,ite_eq_right (hw e),map_zero,zero_mul]

end RootLayer
end SatakeData
end
end

section
noncomputable section
namespace SatakeData.RootLayer
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {K B E : Type} [Field K] [Field B] [Field E] [IsAlgClosed B] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {b : Lattice r} {m : ℤ} {ι : K →+* B}
    (R : RootLayer G w D b m ι) (hG : model G w D)
    (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (j : B →+* E) (hm : 0 < m)

include hS hm in
lemma fits (x : (M E n)ˣ) (hx : ICv.good S x)
    (hh : WN.High (grade w b) m (x.val - 1)) :
    (R.frame hG).fits (j.comp ι) (WN.piece (grade w b) m x.val) := by
  apply ((R.frame hG).fits_iff (j.comp ι) _).mpr
  let t := fun d : HeightRoots D b m => x.val (R.row d) (R.col d)
  refine ⟨t,?_⟩
  ext a c
  rw [WN.piece,Matrix.of_apply]
  by_cases hwt : ∃ d : HeightRoots D b m, w a - w c = d.val.1
  · obtain ⟨d,hw⟩ := hwt
    have hd : grade w b a - grade w b c = m := by
      unfold grade
      rw [←pairing_sub,hw,height_eq]
    rw [ite_eq_left hd,R.encode_entry hG j t a c d hw]
    exact (hG.high_entry S hS j b hm hx hh hd (height_mem d) (R.weight d) (R.param d) hw).symm
  · rw [R.encode_absent hG j t a c (fun d he => hwt ⟨d,he⟩)]
    split
    · next he =>
        symm
        by_contra hn
        obtain ⟨β,hβ⟩ := hG.high_root S hS j b hm hx hh he hn
        have hp : pairing (w a - w c) b = m := (pairing_sub _ _ _).trans he
        exact hwt ⟨⟨(w a - w c,β),Finset.mem_filter.mpr ⟨hβ,hp⟩⟩,rfl⟩
    · rfl

lemma encode_single (d : HeightRoots D b m) (s : E) (a c : Fin n) :
    (R.frame hG).encode (j.comp ι) (Pi.single d s) a c =
      if w a - w c = d.val.1 then j ((R.U d 1).val.val a c) * s else 0 := by
  change (∑ e, (j.comp ι) (R.column e a c) * (Pi.single d s : HeightRoots D b m → E) e) = _
  rw [Finset.sum_eq_single d]
  · rw [Pi.single_eq_same,column]
    split
    · rw [RingHom.comp_apply,R.coef_eq]
    · rw [map_zero,zero_mul]
  · intro e _ hne
    simp [Pi.single_apply,hne,hne.symm]
  · simp

include hS hm in
lemma lift_one (d : HeightRoots D b m) (s : E) :
    ∃ x : (M E n)ˣ, ICv.good S x ∧ WN.High (grade w b) m (x.val-1) ∧
      WN.piece (grade w b) m x.val = (R.frame hG).encode (j.comp ι) (Pi.single d s) ∧
      ∀ A : Subring E, (∀ z, (j.comp ι) z ∈ A) → s ∈ A → ∀ a c, x.val a c ∈ A := by
  have hp := ((hG.2.2.2.2.2.2 d.val.1 d.val.2).mp (height_mem d)).2.1
  obtain ⟨x,hx,hv,_,_,hdiag,hs,hfirst⟩ :=
    (R.param d).extend (d := d.val) hp (R.weight d) S hS j s
  have hw (a c : Fin n) (hne : a ≠ c) (hn : x.val a c ≠ 0) :
      m ≤ grade w b a - grade w b c ∧
      (grade w b a - grade w b c = m → w a - w c = d.val.1) := by
    obtain ⟨q,hq,hwt⟩ := hs a c hne hn
    unfold grade
    rw [←pairing_sub,hwt,pairing_nsmul,height_eq]
    refine ⟨le_mul_of_one_le_right hm.le (by omega),?_⟩
    intro he
    have eq : (q : ℤ) = 1 := mul_left_cancel₀ hm.ne' (he.trans (mul_one m).symm)
    rw [show q = 1 by omega,one_smul]
  refine ⟨x,hx,?_,?_,?_⟩
  · intro a c hlt
    rw [Matrix.sub_apply]
    by_cases he : a = c
    · rw [he,hdiag,Matrix.one_apply_eq,sub_self]
    rw [Matrix.one_apply_ne he,sub_zero]
    exact Classical.byContradiction fun hn => (not_le.mpr hlt) (hw a c he hn).1
  · ext a c
    rw [WN.piece,Matrix.of_apply,R.encode_single]
    by_cases he : w a - w c = d.val.1
    · have hh : grade w b a - grade w b c = m := by
        unfold grade
        rw [←pairing_sub,he,height_eq]
      rw [ite_eq_left hh,ite_eq_left he,hfirst a c he]
    rw [ite_eq_right he]
    split
    · next hh =>
        have hne : a ≠ c := fun h => by rw [h,sub_self] at hh; omega
        exact Classical.byContradiction fun hn => he ((hw a c hne hn).2 hh)
    · rfl
  · intro A hA hs'
    rw [hv]
    apply rootMat_mem w d.val (R.U d) j A hs'
    intro a c
    rw [←R.coef_eq d a c]
    exact hA _

end SatakeData.RootLayer
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY Polynomial
namespace Flow

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
def Ode (x : M k n) (A : M k[X] n) :=
  ∀ i j, derivative (A i j) = (A * x.map (algebraMap k k[X])) i j

lemma right_at {B : Type} [CommRing B] [Algebra k B] (x : M k n)
    (A : M B n) (j : IX n) :
    ev A (WG.right x j) = (A * x.map (algebraMap k B)) j.1 j.2 := by
  simp [ev,WG.right,coords,Matrix.mul_apply]

lemma diff (x : M k n) (f : P k n) :
    ∃ g : P k n, (∀ A, Ode x A → derivative (ev A f) = ev A g) ∧
      ∀ y : M (Jet k 2) n, ev (y * firstJet x) f = ev y f + delta k * ev y g := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_,?_⟩
    · intro A _
      rw [map_zero,ev,MvPolynomial.aeval_C]
      exact derivative_C
    · intro y
      simp only [ev,MvPolynomial.aeval_C,map_zero,mul_zero,add_zero]
  | add f g hf hg =>
    obtain ⟨F,hF,eF⟩ := hf
    obtain ⟨H,hH,eH⟩ := hg
    refine ⟨F+H,?_,?_⟩
    · intro A h
      rw [map_add,map_add,map_add,hF A h,hH A h]
    · intro y
      rw [map_add,eF,eH,map_add,map_add,mul_add,add_add_add_comm]
  | mul_X f j hf =>
    obtain ⟨F,hF,eF⟩ := hf
    refine ⟨F*MvPolynomial.X j + f*WG.right x j,?_,?_⟩
    · intro A h
      have he : derivative (ev (k:=k) A (MvPolynomial.X j)) = ev A (WG.right x j) := by
        rw [right_at,ev,MvPolynomial.aeval_X]
        exact h _ _
      rw [map_mul,derivative_mul,hF A h,he,map_add,map_mul,map_mul]
    · intro y
      have he : ev (k:=k) (y * firstJet x) (MvPolynomial.X j) =
          ev (k:=k) y (MvPolynomial.X j) + delta k * ev y (WG.right x j) := by
        rw [right_at,ev,MvPolynomial.aeval_X,ev,MvPolynomial.aeval_X,firstJet_eq,mul_add,
          mul_one]
        simp only [coords,Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)
      rw [map_mul,eF,he,map_add,map_mul,map_mul]
      have hh : delta k * ev y F * (delta k * ev y (WG.right x j)) = 0 := by
        rw [mul_mul_mul_comm,delta_sq,zero_mul]
      rw [add_mul,mul_add,mul_add,hh]
      simp only [map_mul]
      ring

lemma vanish_diff (h : GroupData G) {x : M k n} (hx : lie G x)
    {f : P k n} (hf : zero G f) :
    ∃ g : P k n, zero G g ∧ ∀ A, Ode x A → derivative (ev A f) = ev A g := by
  obtain ⟨g,hg,eg⟩ := diff x f
  refine ⟨g,?_,hg⟩
  intro y hy
  let q := Algebra.ofId k (Jet k 2)
  have he := point_left h hy ((lie_jet h.one x).mp hx) _ hf
  change ev (y.map q * firstJet x) f = 0 at he
  rw [eg,←ev_map,←ev_map,ev_self,ev_self,hf y hy,map_zero,zero_add] at he
  exact delta_const _ he

theorem point_of_ode [CharZero k] (h : GroupData G) {x : M k n} (hx : lie G x)
    {A : M k[X] n} (ha : Ode x A) (h0 : A.map (aeval (0:k)) = 1) :
    point G A := by
  have all (m : ℕ) (f : P k n) (hf : zero G f) : (ev A f).coeff m = 0 := by
    induction m generalizing f with
    | zero =>
      have he := rational_point h.one _ hf
      rw [← h0,←ev_map] at he
      simpa [coeff_zero_eq_eval_zero] using he
    | succ m ih =>
      obtain ⟨g,hg,eg⟩ := vanish_diff h hx hf
      have e := ih g hg
      rw [← eg A ha,coeff_derivative] at e
      exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast Nat.succ_ne_zero m)
  intro f hf
  ext m
  rw [all m f hf,coeff_zero]

end Flow
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN Polynomial
namespace Flow
variable {k : Type} [Field k] {n : ℕ} {v : Fin n → ℤ} {x : M k n}

lemma nil_of_pos (h : High v 1 x) : IsNilpotent x := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i : Fin n × Fin n => v i.1 - v i.2)).bddAbove
  have hp (m : ℕ) : High v m (x ^ m) := by
    induction m with
    | zero =>
      intro i j e
      rw [pow_zero, Matrix.one_apply_ne (fun he => by subst j; simp at e)]
    | succ m ih =>
      rw [pow_succ,Int.natCast_succ]
      exact ih.mul h
  refine ⟨b.toNat+1, ?_⟩
  ext i j
  have he : v i - v j ≤ b := hb (Set.mem_range_self (i,j))
  exact hp _ i j (by omega)

def curve (x : M k n) (N : ℕ) : M k[X] n :=
  Matrix.of fun i j => ∑ m ∈ Finset.range N, C ((x ^ m) i j / (m.factorial : k)) * X ^ m

lemma curve_coeff {N : ℕ} (hn : x ^ N = 0) (i j : Fin n) (m : ℕ) :
    (curve x N i j).coeff m = (x ^ m) i j / (m.factorial : k) := by
  rw [curve,Matrix.of_apply,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · next h => rw [pow_eq_zero_of_le (not_lt.mp h) hn,Matrix.zero_apply,zero_div]

lemma curve_zero {N : ℕ} (hn : x ^ N = 0) : (curve x N).map (aeval (0:k)) = 1 := by
  ext i j
  have e := curve_coeff hn i j 0
  simpa [coeff_zero_eq_eval_zero] using e

lemma curve_ode [CharZero k] {N : ℕ} (hn : x ^ N = 0) : Ode x (curve x N) := by
  intro i j
  ext m
  rw [coeff_derivative,curve_coeff hn,Matrix.mul_apply,finsetSum_coeff]
  have hm : (m : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hc : ∀ a : k, a / ((m+1).factorial : k) * ((m:k)+1) = a / (m.factorial:k) := by
    intro a
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      div_eq_mul_inv,mul_inv_rev,← mul_assoc,mul_assoc _ ((m:k)+1)⁻¹,inv_mul_cancel₀ hm,
      mul_one,div_eq_mul_inv]
  rw [hc,pow_succ,Matrix.mul_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  change _ = (curve x N i a * C (x a j)).coeff m
  rw [coeff_mul_C,curve_coeff hn,div_mul_eq_mul_div]

lemma curve_one (x : M k n) (N : ℕ) (i j : Fin n) :
    ((curve x N).map (aeval (1:k))) i j =
      ∑ m ∈ Finset.range N, (x ^ m) i j / (m.factorial : k) := by
  rw [Matrix.map_apply,curve,Matrix.of_apply,map_sum]
  simp

end Flow
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeLeading Flow
variable {k : Type} [Field k] {n r : ℕ} {L : Subgroup (M k n)ˣ}
    {u : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

lemma pure_power {x : M k n} {v : Fin n → ℤ} {p : ℤ}
    (h : ∀ i j, x i j ≠ 0 → v i - v j = p)
    (m : ℕ) (i j : Fin n) (hne : (x ^ m) i j ≠ 0) : v i - v j = m * p := by
  induction m generalizing i j with
  | zero =>
    have e : i = j := by
      by_contra hij
      exact hne (by rw [pow_zero,Matrix.one_apply_ne hij])
    simp [e]
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply] at hne
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hy,hz⟩ := mul_ne_zero_iff.mp ha
    rw [Int.natCast_succ,add_mul,one_mul,← ih i a hy,← h a j hz]
    omega

theorem exp_element [CharZero k] (hL : model L u D) (v v' : Fin n → ℤ)
    (τ : Equiv.Perm (Fin n)) {X : M k n} {p q : ℤ}
    (hx : WG.lie (mats L) X) (hne : X ≠ 0) (hp : 0 < p) (_hq : 0 < q)
    (hr : rot τ X = X)
    (hd : ∀ i j, X i j ≠ 0 → v i - v j = p ∧ v' j - v' i = q) :
    ∃ z ∈ L, rot τ z.val = z.val ∧ SatakeLeading.upper v z.val ∧
      z.val ≠ 1 ∧ WG.block (fun i => q * v i + p * v' i) z.val ∧ ∀ i, z.val i i = 1 := by
  have hv := pure_power (fun i j e => (hd i j e).1)
  have ht : High v 1 X := by
    intro i j e
    by_contra h
    have := (hd i j h).1
    omega
  obtain ⟨d,hd0⟩ := nil_of_pos ht
  let N := d + 2
  have hn : X ^ N = 0 := pow_eq_zero_of_le (Nat.le_add_right _ _) hd0
  let Y := (curve X N).map (Polynomial.aeval (1:k))
  have hY := point_map (point_of_ode (group L) hx (curve_ode hn) (curve_zero hn)) (Polynomial.aeval (1:k))
  have ey (i j : Fin n) : Y i j = ∑ m ∈ Finset.range N, (X ^ m) i j / (m.factorial:k) :=
    curve_one X N i j
  have top (i j : Fin n) (he : v i ≤ v j) : Y i j = (1 : M k n) i j := by
    rw [ey,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by unfold N; omega))]
    · simp
    intro m _ hm
    have ez : (X ^ m) i j = 0 := by
      by_contra h
      have ha := hv m i j h
      have := mul_pos (show (0:ℤ) < m by omega) hp
      omega
    rw [ez,zero_div]
  have hy : IsUnit Y := by
    have hhi : High v 1 (Y - 1) := by
      intro i j hij
      rw [Matrix.sub_apply,top i j (by omega),sub_self]
    simpa using (nil_of_pos hhi).isUnit_add_one
  obtain ⟨z,hz,e⟩ := hL.isClosed _ hy hY
  refine ⟨z,hz,?_⟩
  rw [e]
  refine ⟨?_,fun i j ne h => (top i j h).trans (Matrix.one_apply_ne ne),?_,?_,
    fun i => (top i i le_rfl).trans (Matrix.one_apply_eq _)⟩
  · have rp (m : ℕ) : rot τ (X ^ m) = X ^ m := by
      induction m with
      | zero => rw [pow_zero,rot_one]
      | succ m ih => rw [pow_succ,rot_mul,ih,hr]
    ext i j
    change Y (τ i) (τ j) = Y i j
    rw [ey,ey]
    apply Finset.sum_congr rfl
    intro m _
    rw [show (X^m) (τ i) (τ j) = (X^m) i j from congrArg (fun a : M k n => a i j) (rp m)]
  · intro e1
    apply hne
    ext i j
    by_contra h
    have he : X i j ≠ 0 := h
    have hab := (hd i j he).1
    have hij : i ≠ j := fun eq => by subst j; omega
    have hval : Y i j = X i j := by
      rw [ey,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by unfold N; omega))]
      · simp
      intro m _ hm
      have ez : (X ^ m) i j = 0 := by
        by_contra hm'
        have e' := (hv m i j hm').symm.trans hab
        have := mul_right_cancel₀ hp.ne' (e'.trans (one_mul p).symm)
        omega
      rw [ez,zero_div]
    exact he (hval.symm.trans (by rw [e1,Matrix.one_apply_ne hij]))
  · let b := fun i => q * v i + p * v' i
    have hb (i j : Fin n) (hij : X i j ≠ 0) : b i - b j = 0 := by
      obtain ⟨e1,e2⟩ := hd i j hij
      unfold b
      rw [←e1,←e2]
      ring
    intro i j hij
    rw [ey]
    apply Finset.sum_eq_zero
    intro m _
    have ez : (X ^ m) i j = 0 := by
      by_contra ho
      exact hij (sub_eq_zero.mp ((pure_power hb m i j ho).trans (mul_zero _)))
    rw [ez,zero_div]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WN LiuWeyl.WY
variable {E : Type} [Field E] {n : ℕ} {v : Fin n → ℤ} {m : ℤ}

lemma mat_mul_mem (R : Subring E) {x y : M E n}
    (hx : ∀ i j, x i j ∈ R) (hy : ∀ i j, y i j ∈ R) : ∀ i j, (x*y) i j ∈ R := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem (fun a _ => R.mul_mem (hx i a) (hy a j))

lemma mat_one_mem (R : Subring E) (i j : Fin n) : (1 : M E n) i j ∈ R := by
  by_cases h : i = j
  · rw [h,Matrix.one_apply_eq];exact R.one_mem
  rw [Matrix.one_apply_ne h];exact R.zero_mem

lemma level_one (v : Fin n → ℤ) (hm : 0 < m) :
    High v m ((1 : M E n) - 1) ∧ piece v m (1 : M E n) = 0 := by
  refine ⟨fun i j _ => by rw [sub_self,Matrix.zero_apply],?_⟩
  ext i j
  rw [piece,Matrix.of_apply,Matrix.zero_apply]
  split
  · next e => exact Matrix.one_apply_ne (fun h => by rw [h] at e;omega)
  · rfl

lemma level_mul {x y : M E n} (hm : 0 < m)
    (hx : High v m (x-1)) (hy : High v m (y-1)) :
    High v m (x*y-1) ∧ piece v m (x*y) = piece v m x + piece v m y := by
  have eq : x*y-1 = (x-1)*(y-1)+(x-1)+(y-1) := by
    rw [sub_mul,mul_sub,one_mul,mul_one]; abel
  have he (i j : Fin n) (hij : v i - v j ≤ m) :
      (x*y-1) i j = (x-1) i j + (y-1) i j := by
    rw [eq,Matrix.add_apply,Matrix.add_apply,(hx.mul hy) i j (by omega),zero_add]
  constructor
  · intro i j e
    rw [he i j e.le,hx i j e,hy i j e,zero_add]
  ext i j
  simp only [piece,Matrix.of_apply,Matrix.add_apply]
  split
  · next e =>
      have h := he i j e.le
      have hn : i ≠ j := fun hi => by rw [hi] at e;omega
      simpa only [Matrix.sub_apply,Matrix.one_apply_ne hn,sub_zero] using h
  · rw [zero_add]

lemma level_high {x : M E n} (hm : 0 < m) (hx : High v m (x-1)) : High v 0 x := by
  intro i j h
  have e := hx i j (h.trans hm)
  rwa [Matrix.sub_apply,Matrix.one_apply_ne (fun a => by rw [a] at h;omega),sub_zero] at e

lemma level_inv {x : (M E n)ˣ} (hm : 0 < m) (hx : High v m (x.val-1)) :
    High v m (x.inv-1) ∧ piece v m x.inv = -piece v m x.val := by
  have hi : High v 0 x.inv := by
    change High v 0 (x⁻¹).val
    rw [Matrix.coe_units_inv]
    exact (level_high hm hx).inv x.isUnit
  have he := hx.mul hi
  rw [add_zero,sub_mul,x.val_inv,one_mul] at he
  have hh : High v m (x.inv-1) := by
    intro i j hj
    rw [← neg_sub,Matrix.neg_apply,he i j hj,neg_zero]
  have hu := (level_mul hm hh hx).2
  rw [x.inv_val,(level_one v hm).2] at hu
  exact ⟨hh,eq_neg_of_add_eq_zero_left hu.symm⟩

lemma mat_inv_mem (R : Subring E) {x : (M E n)ˣ} (hm : 0 < m)
    (hx : High v m (x.val-1)) (hr : ∀ i j, x.val i j ∈ R) : ∀ i j, x.inv i j ∈ R := by
  have eq : x.inv = 1 - (x.val - 1) * x.inv := by
    rw [sub_mul,x.val_inv,one_mul,sub_sub_cancel]
  have ih (d : ℕ) (i j : Fin n) (e : v i - v j < d) : x.inv i j ∈ R := by
    induction d generalizing i j with
    | zero =>
      have hh := (level_inv hm hx).1
      rw [level_high hm hh _ _ (by omega)]
      exact R.zero_mem
    | succ d ind =>
      rw [eq,Matrix.sub_apply,Matrix.mul_apply]
      apply R.sub_mem (mat_one_mem _ _ _)
      apply sum_mem
      intro a _
      by_cases h : v i - v a < m
      · rw [hx i a h,zero_mul];exact R.zero_mem
      apply R.mul_mem _ (ind a j (by omega))
      rw [Matrix.sub_apply]
      exact R.sub_mem (hr _ _) (mat_one_mem _ _ _)
  exact fun i j => ih ((v i - v j).toNat+1) i j (by omega)

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN

variable {K B E : Type} [Field K] [Field B] [Field E] [IsAlgClosed B] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)} {b : Lattice r} {m : ℤ} {ι : K →+* B}

theorem RootLayer.lift (R : RootLayer G w D b m ι) (hG : model G w D)
    (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (j : B →+* E) (hm : 0 < m) (t : HeightRoots D b m → E) :
    ∃ x : (M E n)ˣ, ICv.good S x ∧ High (grade w b) m (x.val-1) ∧
      piece (grade w b) m x.val = (R.frame hG).encode (j.comp ι) t ∧
      ∀ A : Subring E, (∀ z, (j.comp ι) z ∈ A) → (∀ i, t i ∈ A) → ∀ a c, x.val a c ∈ A := by
  letI := j.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE j S G hS
  have build (F : Finset (HeightRoots D b m)) :
      ∃ x : (M E n)ˣ, ICv.good S x ∧ High (grade w b) m (x.val-1) ∧
        piece (grade w b) m x.val =
          (R.frame hG).encode (j.comp ι) (∑ d ∈ F, (Pi.single d (t d) : HeightRoots D b m → E)) ∧
        ∀ A : Subring E, (∀ z, (j.comp ι) z ∈ A) → (∀ i, t i ∈ A) → ∀ a c, x.val a c ∈ A := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨hh,he⟩ := level_one (E := E) (grade w b) hm
      refine ⟨1,(hQ _).mp Q.one_mem,hh,?_,fun A _ _ => mat_one_mem A⟩
      rw [Finset.sum_empty,Descent.Frame.enc_zero]
      exact he
    | @insert d F hd ih =>
      obtain ⟨y,hy,hyh,hye,hya⟩ := ih
      obtain ⟨x,hx,hxh,hxe,hxa⟩ := R.lift_one hG S hS j hm d (t d)
      obtain ⟨hh,he⟩ := level_mul hm hxh hyh
      refine ⟨x*y,(hQ _).mp (Q.mul_mem ((hQ _).mpr hx) ((hQ _).mpr hy)),hh,?_,?_⟩
      · rw [Units.val_mul,he,hxe,hye,Finset.sum_insert hd,Descent.Frame.enc_add]
      · intro A hA ht
        exact mat_mul_mem A (hxa A hA (ht d)) (hya A hA ht)
  have hsum : ∑ d : HeightRoots D b m, (Pi.single d (t d) : HeightRoots D b m → E) = t := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro e _ hne
      simp [Pi.single_apply,hne,hne.symm]
    · simp
  have hall := build Finset.univ
  rwa [hsum] at hall

theorem model.level_frame [IsAlgClosed K] (hG : model G w D)
    (p : ℕ) [Fact p.Prime] [CharP B p]
    (S : Set (MvPolynomial (Bi n) ℤ)) (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (ι : K →+* B) (b : Lattice r) {m : ℤ} (hm : 0 < m) :
    ∃ P : Descent.Frame K (HeightRoots D b m) n, ∀ (E : Type) [Field E] (j : B →+* E),
      (∀ x : (M E n)ˣ, ICv.good S x → High (grade w b) m (x.val-1) →
        P.fits (j.comp ι) (piece (grade w b) m x.val)) ∧
      ∀ (A O : Subring E), (∀ z, (j.comp ι) z ∈ A) → (∀ z, (j.comp ι) z ∈ O) →
        ∀ t : HeightRoots D b m → E, (∀ i, t i ∈ A) →
        ∃ x : (M E n)ˣ, ICv.good S x ∧ High (grade w b) m (x.val-1) ∧
          piece (grade w b) m x.val = P.encode (j.comp ι) t ∧
          (∀ a c, x.val a c ∈ A) ∧ ((∀ i, t i ∈ O) → ∀ a c, x.val a c ∈ O) := by
  obtain ⟨R⟩ := hG.root_layer p S hS ι b m
  refine ⟨R.frame hG,?_⟩
  intro E _ j
  refine ⟨R.fits hG S hS j hm,?_⟩
  intro A O hA hO t ht
  obtain ⟨x,hx,hh,he,hmemb⟩ := R.lift hG S hS j hm t
  exact ⟨x,hx,hh,he,hmemb A hA ht,hmemb O hO⟩

end SatakeData
end
end
