import Mathlib

open Finset MeasureTheory
namespace U05HC

theorem h1 : (∀ (G : Type) [Group G] (t k x m : G) (a : G ≃* G) (X I U : Subgroup G)
      (r : ℕ) (v : Fin r → G → ℝ) (l : Fin r → ℕ) (C L R : ℝ)
      (p F : G → G) (f : G → ℂ),
      let w := fun h => t*a.symm h*t⁻¹
      let z := a (t⁻¹*(k⁻¹*x*k)*t)
      0 ≤ R → 2*R ≤ L → C ≤ R → (∀ i, 0 < l i) →
      (∀ h ∈ X, ∀ i, (l i:ℝ)*(L-R) ≤ v i (w h)) →
      (∀ h ∈ X, (∀ i, C ≤ v i (w h)) → w h ∈ I) →
      (∀ h ∈ X, h⁻¹*z*h = p h * F h ∧ a.symm (p h)*m⁻¹ ∈ U) →
      (∀ u ∈ U, ∀ y, f (u*y)=f y) →
      (w '' (X:Set G) ⊆ I) ∧ ∀ h ∈ X,
        t⁻¹*((k*w h)⁻¹*x*(k*w h))*t = a.symm (h⁻¹*z*h) ∧
        f (t⁻¹*((k*w h)⁻¹*x*(k*w h))*t)=f (m*a.symm (F h))) := by
  intro G _ t k x m a X I U r v l C L R p F f w z hR hL hC hl hv hI hP hf
  constructor
  · rintro _ ⟨h,hh,rfl⟩
    apply hI h hh
    intro i
    refine hC.trans (le_trans ?_ (hv h hh i))
    have h1 : (1:ℝ) ≤ l i := by exact_mod_cast hl i
    exact (show R ≤ L-R by linarith).trans (le_mul_of_one_le_left (by linarith) h1)
  intro h hh
  have he : t⁻¹*((k*w h)⁻¹*x*(k*w h))*t = a.symm (h⁻¹*z*h) := by
    simp only [w,z,map_mul,map_inv,MulEquiv.symm_apply_apply]
    group
  refine ⟨he,?_⟩
  rw [he,(hP h hh).1,map_mul]
  simpa only [mul_assoc,inv_mul_cancel_left] using
    hf _ (hP h hh).2 (m*a.symm (F h))

theorem h2 : (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
      (r s : ℕ) (C δ : ℝ) (h : ℕ → (Fin r → F) → (Fin s → F))
      (b : ℕ → F) (X : Set (Fin r → F)),
      0 ≤ C → 0 ≤ δ → (∀ n, ‖b n‖ ≤ δ) →
      (∀ n, ∀ x ∈ X, ‖h n x‖ ≤ C ∧ ∀ y ∈ X, ‖h n x-h n y‖ ≤ C*‖x-y‖) →
      (∀ x ∈ X, Summable (fun n => b n • h n x)) →
      let E := fun x => ∑' n, b n • h n x
      ∀ x ∈ X, ‖E x‖ ≤ C*δ ∧ ∀ y ∈ X, ‖E x-E y‖ ≤ C*δ*‖x-y‖) := by
  intro F _ _ _ r s C δ h b X hC hδ hb hh hs E x hx
  constructor
  · apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro n
    rw [norm_smul,mul_comm]
    exact mul_le_mul (hh n x hx).1 (hb n) (norm_nonneg _) hC
  intro y hy
  dsimp only [E]
  rw [← (hs x hx).tsum_sub (hs y hy)]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [← smul_sub,norm_smul]
  exact (mul_le_mul (hb n) ((hh n x hx).2 y hy) (norm_nonneg _) hδ).trans_eq
    (by ring)

noncomputable def cut {F : Type} [Field F] {r : ℕ} (w : Fin r → F) (c : F) :
    (Fin r → F) →ₗ[F] (Fin r → F) := by
  classical
  exact LinearMap.pi fun j => if w j = c then LinearMap.proj j else 0

theorem cutEval {F : Type} [Field F] {r : ℕ} (w : Fin r → F) (c : F)
    (y : Fin r → F) (j : Fin r) [Decidable (w j = c)] :
    cut w c y j = if w j = c then y j else 0 := by
  by_cases h : w j = c <;> simp [cut,h]

theorem h3 : (∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
      (r d : ℕ) (w : Fin r → F) (a : Fin d → F) (ι : (Fin d → F) →ₗ[F] (Fin r → F))
      (g : (Fin d → F) → (Fin r → F)),
      let X := Fin d → F
      let Y := Fin r → F
      let A := fun x : X => fun i => a i * x i
      let W := fun y : Y => fun j => w j * y j
      Function.Injective ι → (∀ x, ι (A x)=W (ι x)) →
      HasStrictFDerivAt g ι.toContinuousLinearMap 0 → g 0=0 →
      ∃ p : Y →ₗ[F] X, (∀ x, p (ι x)=x) ∧ (∀ y, p (W y)=A (p y)) ∧
        HasStrictFDerivAt (fun x => p (g x)) (ContinuousLinearMap.id F X) 0 ∧
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧
          Set.BijOn (fun x => p (g x)) U V) := by
  classical
  intro F _ _ r d w a ι g X Y A W hi he hg h0
  obtain ⟨l,hl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hc (c : F) : ι.comp (cut a c) = (cut w c).comp ι := by
    apply LinearMap.pi_ext
    intro i v
    have ha : A (Pi.single i v) = a i • Pi.single i v := by
      funext j; by_cases hj : j = i <;> simp [A,hj]
    have ht : cut a c (Pi.single i v) =
        if a i = c then Pi.single i v else 0 := by
      funext j
      by_cases hj : j = i <;> by_cases h : a i = c <;>
        simp [cutEval,hj,h]
    funext j
    have h := congrFun (he (Pi.single i v)) j
    rw [ha,map_smul] at h
    change a i * ι (Pi.single i v) j = w j * ι (Pi.single i v) j at h
    rw [LinearMap.comp_apply,ht,LinearMap.comp_apply,cutEval]
    by_cases hz : ι (Pi.single i v) j = 0
    · split <;> simp [hz]
    · have hw := mul_right_cancel₀ hz h
      by_cases h1 : a i = c <;> simp [←hw,h1]
  let p : Y →ₗ[F] X := LinearMap.pi fun i =>
    (LinearMap.proj i).comp (l.comp (cut w (a i)))
  have hp (x : X) : p (ι x) = x := by
    funext i
    change l ((cut w (a i)).comp ι x) i = x i
    rw [← hc,LinearMap.comp_apply,← LinearMap.comp_apply (f:=l) (g:=ι),hl]
    simp [cutEval]
  refine ⟨p,hp,?_,?_⟩
  · intro y
    funext i
    have ht : cut w (a i) (W y) = a i • cut w (a i) y := by
      funext j
      by_cases hh : w j = a i <;> simp [cutEval,W,hh]
    change l (cut w (a i) (W y)) i = a i * l (cut w (a i) y) i
    rw [ht,map_smul]; rfl
  have hd : HasStrictFDerivAt (fun x => p (g x)) (ContinuousLinearMap.id F X) 0 := by
    have idp : p.toContinuousLinearMap.comp ι.toContinuousLinearMap = ContinuousLinearMap.id F X :=
      ContinuousLinearMap.ext hp
    rw [← idp]
    exact p.toContinuousLinearMap.hasStrictFDerivAt.comp _ hg
  have heq : HasStrictFDerivAt (fun x => p (g x))
      (ContinuousLinearEquiv.refl F X).toContinuousLinearMap 0 := hd
  let e := heq.toOpenPartialHomeomorph _
  have hs : 0 ∈ e.source := heq.mem_toOpenPartialHomeomorph_source
  refine ⟨hd,e.source,e.target,e.open_source,e.open_target,hs,?_,e.bijOn⟩
  have ht : p (g 0) ∈ e.target := e.mapsTo hs
  simpa [h0] using ht

theorem detBound {F : Type} [NontriviallyNormedField F] {r : ℕ} {M : ℝ}
    (m : Matrix (Fin r) (Fin r) F) (h : ∀ i j, ‖m i j‖ ≤ M) :
    ‖m.det‖ ≤ (Fintype.card (Equiv.Perm (Fin r)):ℝ)*M^r := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin r), M^r := by
      refine sum_le_sum fun σ _ => ?_
      have hs : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [norm_mul,hs,one_mul,norm_prod]
      simpa using (prod_le_prod₀ (s:=univ) (f:=fun i => ‖m (σ i) i‖) (g:=fun _ => M)
        (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i))
    _ = _ := by simp

theorem h4 : (∀ (F : Type) [NontriviallyNormedField F] (r : ℕ) (M : ℝ),
      1 ≤ M → ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : (Fin r → F) ≃L[F] (Fin r → F)),
        ‖A.toContinuousLinearMap‖ ≤ M →
        ‖A.symm.toContinuousLinearMap‖ ≤ C / ‖LinearMap.det A.toLinearMap‖) := by
  intro F _ r M hM
  let D := (Fintype.card (Equiv.Perm (Fin r)):ℝ)*M^r
  have hM' : 0 < M := by linarith
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max 1 (r*D),le_max_left ..,?_⟩
  intro A hA
  let m := LinearMap.toMatrix' A.toLinearMap
  have hd : m.det = LinearMap.det A.toLinearMap := LinearMap.det_toMatrix' _
  have h0 : 0 < ‖LinearMap.det A.toLinearMap‖ := norm_pos_iff.mpr fun he =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he) (LinearMap.ker_eq_bot.mpr A.injective)
  have hm (i j : Fin r) : ‖m.adjugate i j‖ ≤ D := by
    rw [Matrix.adjugate_apply]
    apply detBound
    intro a b
    by_cases ha : a = j
    · subst a
      rw [Matrix.updateRow_self]
      exact (norm_le_pi_norm _ b).trans (by rw [Pi.norm_single,norm_one];exact hM)
    rw [Matrix.updateRow_ne ha]
    unfold m
    rw [LinearMap.toMatrix'_apply]
    exact (norm_le_pi_norm _ a).trans ((A.toContinuousLinearMap.le_opNorm _).trans
      (by simp only [Pi.norm_single,norm_one,mul_one];exact hA))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [div_mul_eq_mul_div,le_div_iff₀ h0,mul_comm,← hd,← norm_smul]
  have he : m.adjugate.mulVec x = m.det • (A.symm x) := by
    have hy : m.mulVec (A.symm x) = x := by
      unfold m; rw [LinearMap.toMatrix'_mulVec];exact A.apply_symm_apply x
    calc
      _ = m.adjugate.mulVec (m.mulVec (A.symm x)) := by rw [hy]
      _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  change ‖m.det • A.symm x‖ ≤ _
  rw [← he]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Matrix.mulVec,dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, D*‖x‖ := sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (hm i j) (norm_le_pi_norm x j) (norm_nonneg _) hD
    _ = (r*D)*‖x‖ := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

theorem h5 : (∀ (F : Type) [NontriviallyNormedField F] (r j : ℕ) (π c : F)
      (d k : Fin r → ℕ),
      0<‖π‖ → ‖π‖<1 → 0<j → (∀ i, 0<d i) → c ≠ 0 →
      π^(∑ i, d i*k i)*c=π^j*c →
      (∑ i, d i*k i)=j ∧
      ((∃ i, j ≤ d i ∧ 0 < k i) → ∃ i, d i=j ∧ k i=1 ∧ ∀ l, l≠i → k l=0)) := by
  intro F _ r j π c d k h0 h1 _ hd hc e
  have he : (∑ i, d i*k i) = j := by
    apply (pow_right_strictAnti₀ h0 h1).injective
    simpa only [norm_pow] using congrArg norm (mul_right_cancel₀ hc e)
  refine ⟨he,?_⟩
  rintro ⟨i,hi,hk⟩
  have hu : d i*k i ≤ j := he ▸ single_le_sum (f:=fun l => d l*k l)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hd' := hd i
  have hm := Nat.le_mul_of_pos_right (d i) hk
  have hdi : d i = j := by omega
  have hki : k i = 1 := by
    have : d i*k i ≤ d i*1 := by omega
    exact le_antisymm (Nat.le_of_mul_le_mul_left this hd') hk
  refine ⟨i,hdi,hki,?_⟩
  have hz : ∑ l ∈ univ.erase i, d l*k l = 0 := by
    have := sum_erase_add univ (fun l => d l*k l) (mem_univ i)
    simpa only [he,hki,mul_one,hdi,Nat.add_eq_right] using this
  intro l hl
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz l
    (mem_erase.mpr ⟨hl,mem_univ l⟩))).resolve_left (hd l).ne'

theorem h6 : (∀ (r : ℕ) (b : Fin r → ℝ) (n C : ℝ),
      0 ≤ C → (∑ i, b i) ≤ n/2+C → (∀ i, -C ≤ b i) →
        (∑ i, max 0 (b i)) ≤ n/2+(r+1)*C) := by
  intro r b n C hC hs hb
  calc
    _ ≤ ∑ i, (b i+C) := sum_le_sum fun i _ => max_le
      (by linarith [hb i]) (le_add_of_nonneg_right hC)
    _ ≤ _ := by rw [sum_add_distrib]; simp; linarith

theorem triangular {F : Type} [NontriviallyNormedField F] {r d : ℕ}
    (A : Fin r → (Fin d → F) ≃L[F] (Fin d → F))
    (B : Fin r → (Fin r → Fin d → F) → (Fin d → F))
    (hb : ∀ j x y, (∀ i, i < j → x i = y i) → B j x = B j y) :
    Function.Bijective (fun x j => A j (x j) + B j x) := by
  constructor
  · intro x y h
    funext i
    induction i using WellFoundedLT.induction with
    | ind j ih =>
      apply (A j).injective
      have e : A j (x j) + B j x = A j (y j) + B j y := congrFun h j
      rw [hb _ _ _ ih] at e
      exact add_right_cancel e
  intro y
  have h (k : ℕ) (hkr : k ≤ r) : ∃ x, ∀ j : Fin r,
      j.val < k → A j (x j) + B j x = y j := by
    induction k with
    | zero => exact ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      let i : Fin r := ⟨k,hkr⟩
      let z := Function.update x i ((A i).symm (y i - B i x))
      have hz (l : Fin r) (hl : l < i) : z l = x l :=
        Function.update_of_ne hl.ne _ _
      refine ⟨z,fun j hj => ?_⟩
      have hji : j ≤ i := Fin.le_def.mpr (by exact Nat.lt_succ_iff.mp hj)
      rw [hb j z x (fun l hl => hz l (hl.trans_le hji))]
      rcases hji.eq_or_lt with rfl|hlt
      · simp [z]
      · rw [hz j hlt]; exact hx j hlt
  obtain ⟨x,hx⟩ := h r le_rfl
  exact ⟨x,funext fun j => hx j j.isLt⟩

theorem diff_le {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V]
    {x y : V} {D : ℝ} (hx : ‖x‖ ≤ D) (hy : ‖y‖ ≤ D) : ‖x-y‖ ≤ D := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

theorem h7 : (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (r d : ℕ) (q M : ℝ), 1 < q → 1 ≤ M →
      let V := Fin d → F
      let E := Fin r → V
      ∃ C : ℝ, 1≤C ∧ ∀ (A : Fin r → V ≃L[F] V)
        (B : Fin r → E → V) (b : Fin r → ℝ),
        let T := fun x : E => fun j => A j (x j)+B j x
        (∀ j, 0 ≤ b j ∧ ‖(A j).symm.toContinuousLinearMap‖ ≤ M*q^(b j) ∧ B j 0=0) →
        (∀ j x y, (∀ i, i < j → x i=y i) → B j x=B j y) →
        (∀ j x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖B j x-B j y‖ ≤ M*‖x-y‖) →
        ∃ inv : E → E, Function.LeftInverse inv T ∧ Function.RightInverse inv T ∧
          ∀ y z, C*q^(∑ j, b j)*‖y‖ < 1 → C*q^(∑ j, b j)*‖z‖ < 1 →
          ‖inv y‖ < 1 ∧ ∀ j, ‖inv y j - inv z j‖ ≤
            C*q^(∑ i ∈ Finset.univ.filter (fun i => i ≤ j), b i)*‖y-z‖) := by
  intro F _ _ r d q M hq hM V E
  have hm : 0 < M := by linarith
  have hq0 : 0 < q := by linarith
  have hm2 : 1 ≤ M*M := one_le_mul_of_one_le_of_one_le hM hM
  let P := (M*M)^r
  refine ⟨P,one_le_pow₀ hm2,?_⟩
  intro A B b T ha hb hl
  let e : E ≃ E := Equiv.ofBijective T (triangular A B hb)
  have he (x : E) (j) : e x j = A j (x j) + B j x := rfl
  have he0 : e 0 = 0 := by
    funext j; rw [he]; simp [E, (ha j).2.2]
  let S (j : Fin r) := univ.filter (fun i => i ≤ j)
  let L (j : Fin r) := univ.filter (fun i => i < j)
  let D (k : ℕ) (s : Finset (Fin r)) := (M*M)^k*q^(∑ i ∈ s, b i)
  have dm {k l} {s t} (hk : k ≤ l) (hst : s ⊆ t) : D k s ≤ D l t :=
    mul_le_mul (pow_le_pow_right₀ hm2 hk)
      (Real.rpow_le_rpow_of_exponent_le hq.le
        (sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => (ha i).1)))
      (by positivity) (by positivity)
  have dp (k s) : 1 ≤ D k s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm2)
    (Real.one_le_rpow hq.le (sum_nonneg fun i _ => (ha i).1))
  let small (x : E) := D r univ * ‖e x‖ < 1
  have s0 : small 0 := by simp [small,he0]
  have key (j : Fin r) : ∀ x z, small x → small z →
      ‖x j - z j‖ ≤ D (j.val+1) (S j) * ‖e x-e z‖ := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      let R := D j.val (L j)
      have hR : 1 ≤ R := dp _ _
      have hr : 0 ≤ R := le_trans zero_le_one hR
      let tr (x : E) : E := fun i => if i < j then x i else 0
      have ht (x z) (hx : small x) (hz : small z) :
          ‖tr x - tr z‖ ≤ R * ‖e x - e z‖ := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro i
        rw [Pi.sub_apply]
        by_cases hi : i < j
        · simp only [tr,ite_eq_left hi]
          exact (ih i hi x z hx hz).trans
            (mul_le_mul_of_nonneg_right (dm (Fin.lt_def.mp hi)
              (show S i ⊆ L j from fun a h =>
                mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp h).2 hi⟩)) (norm_nonneg _))
        · simp only [tr,ite_eq_right hi,sub_zero,norm_zero]; positivity
      have ht1 (x) (hx : small x) : ‖tr x‖ ≤ 1 := by
        have ht0 : tr 0 = 0 := by funext i; change (if i < j then (0:V) else 0) = 0; simp
        have h := ht x 0 hx s0
        rw [ht0,he0,sub_zero,sub_zero] at h
        exact h.trans ((mul_le_mul_of_nonneg_right
          (dm j.isLt.le (subset_univ (L j))) (norm_nonneg _)).trans (le_of_lt hx))
      intro x z hx hz
      have hbj (y) : B j y = B j (tr y) :=
        hb j y _ (fun i hi => by simp [tr,hi])
      have hB : ‖B j x - B j z‖ ≤ M*(R*‖e x-e z‖) := by
        rw [hbj x,hbj z]
        exact (hl j _ _ (ht1 _ hx) (ht1 _ hz)).trans
          (mul_le_mul_of_nonneg_left (ht x z hx hz) hm.le)
      have he' : (A j) (x j - z j) = (e x-e z) j - (B j x-B j z) := by
        rw [map_sub,Pi.sub_apply,he,he]; abel
      have hd : ‖A j (x j-z j)‖ ≤ M*(R*‖e x-e z‖) := by
        rw [he']
        exact diff_le ((norm_le_pi_norm _ j).trans
          ((le_mul_of_one_le_left (norm_nonneg _) hR).trans
            (le_mul_of_one_le_left (by positivity) hM))) hB
      have hd' : S j = insert j (L j) := by
        ext i
        simp [S,L,le_iff_eq_or_lt]
      calc
        _ = ‖(A j).symm.toContinuousLinearMap (A j (x j-z j))‖ := by simp
        _ ≤ ‖(A j).symm.toContinuousLinearMap‖ * ‖A j (x j-z j)‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M*q^(b j)) * (M*(R*‖e x-e z‖)) :=
          mul_le_mul (ha j).2.1 hd (norm_nonneg _) (by positivity)
        _ = _ := by
          unfold R D
          rw [hd',sum_insert (by simp [L]),pow_succ,Real.rpow_add hq0]
          ring
  have hbound (x z) (hx : small x) (hz : small z) (j) :
      ‖x j-z j‖ ≤ D r (S j)*‖e x-e z‖ :=
    (key j x z hx hz).trans (mul_le_mul_of_nonneg_right (dm j.isLt le_rfl) (norm_nonneg _))
  refine ⟨e.symm,e.left_inv,e.right_inv,?_⟩
  intro y z hy hz
  have sy : small (e.symm y) := by unfold small; rw [e.apply_symm_apply]; exact hy
  have sz : small (e.symm z) := by unfold small; rw [e.apply_symm_apply]; exact hz
  constructor
  · apply (pi_norm_lt_iff zero_lt_one).mpr
    intro j
    have h := hbound _ _ sy s0 j
    rw [Pi.zero_apply,sub_zero,he0,sub_zero] at h
    exact lt_of_le_of_lt (h.trans (mul_le_mul_of_nonneg_right
      (dm le_rfl (subset_univ _)) (norm_nonneg _))) sy
  intro j
  have h := hbound _ _ sy sz j
  rw [e.apply_symm_apply,e.apply_symm_apply] at h
  exact h

open scoped NNReal ENNReal
open Matrix Metric Filter Topology
open scoped NNReal ENNReal
open Matrix Metric
section Scaling
variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {d : ℕ}
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure]

theorem invol (L : (Fin d → F) →ₗ[F] (Fin d → F)) (hi : Function.Involutive L)
    (s : Set (Fin d → F)) : μ (L ⁻¹' s) = μ s := by
  let e := (LinearEquiv.ofBijective L hi.bijective).toContinuousLinearEquiv.toContinuousAddEquiv
  have he : e.trans e = ContinuousAddEquiv.refl _ := by
    ext x i; exact congrFun (hi x) i
  have hd : addEquivAddHaarChar e = 1 := by
    have h : addEquivAddHaarChar e * addEquivAddHaarChar e = 1 := by
      rw [← addEquivAddHaarChar_trans,he,addEquivAddHaarChar_refl]
    have hr := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
    simp only [NNReal.coe_mul,NNReal.coe_one] at hr
    apply NNReal.eq
    rw [NNReal.coe_one]
    nlinarith [(addEquivAddHaarChar e).coe_nonneg]
  have h := addEquivAddHaarChar_smul_preimage μ (X:=s) e
  rw [hd,one_smul] at h
  exact h

theorem paired (L R : (Fin d → F) →ₗ[F] (Fin d → F)) (hi : Function.Involutive R)
    (hj : Function.Involutive (R.comp L)) (s : Set (Fin d → F)) : μ (L ⁻¹' s) = μ s := by
  have he : (R.comp L) ⁻¹' (R ⁻¹' s) = L ⁻¹' s := by
    ext x; change R (R (L x)) ∈ s ↔ L x ∈ s; rw [hi]
  rw [← he,invol μ _ hj,invol μ _ hi]

omit [CompleteSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] in
theorem diagEval (u : Fin d → F) (x : Fin d → F) (i) :
    toLin' (diagonal u) x i = u i * x i := by
  simp [toLin'_apply,mulVec,dotProduct,diagonal_apply]

theorem slVol [Nontrivial (Fin d)] (A : SpecialLinearGroup (Fin d) F)
    (s : Set (Fin d → F)) : μ (toLin' A.val ⁻¹' s) = μ s := by
  revert s
  apply SpecialLinearGroup.diagonal_transvection_induction'
    (fun A : SpecialLinearGroup (Fin d) F => ∀ s, μ (toLin' A.val ⁻¹' s) = μ s) A
  · intro i j hij c hc s
    rw [SpecialLinearGroup.diag2n_coe]
    let R : (Fin d → F) →ₗ[F] (Fin d → F) :=
      LinearMap.pi fun k => LinearMap.proj (Equiv.swap i j k)
    apply paired μ _ R
    · intro x; funext k; simp [R]
    intro x; funext k
    simp only [LinearMap.comp_apply,R,LinearMap.pi_apply,LinearMap.proj_apply,diagEval]
    by_cases hi : k = i
    · simp [hi,hij.symm,inv_mul_cancel_left₀ hc]
    by_cases hj : k = j
    · simp [hj,hij.symm,mul_inv_cancel_left₀ hc]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]
  · intro i j hij a s
    change μ (toLin' (transvection i j a) ⁻¹' s) = μ s
    let R := toLin' (diagonal (fun k => if k = i then (-1:F) else 1))
    apply paired μ _ R
    · intro x; funext k; simp only [R,diagEval]; by_cases h : k = i <;> simp [h]
    intro x; funext k
    have eq (v : Fin d → F) (l : Fin d) :
        toLin' (transvection i j a) v l = v l + if l=i then a*v j else 0 := by
      by_cases hl : l=i <;> simp [toLin'_apply,transvection,single_mulVec_eq,hl]
    simp only [LinearMap.comp_apply,R,diagEval,eq]
    by_cases h : k = i <;> simp [h,hij.symm]
  · intro A B ha hb s
    change μ (toLin' (A.val * B.val) ⁻¹' s) = _
    rw [toLin'_mul]
    exact (hb _).trans (ha s)

theorem detOneVol (A : Matrix (Fin d) (Fin d) F) (hd : A.det = 1)
    (s : Set (Fin d → F)) : μ (toLin' A ⁻¹' s) = μ s := by
  rcases subsingleton_or_nontrivial (Fin d) with h|h
  · have hA : A = 1 := by
      ext i j
      let : Unique (Fin d) := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
      rw [det_unique] at hd
      rw [Subsingleton.elim j i,one_apply_eq]
      exact hd
    rw [hA,toLin'_one]; rfl
  exact slVol μ ⟨A,hd⟩ s

theorem unitVol (L : (Fin d → F) →ₗ[F] (Fin d → F))
    (hd : ‖LinearMap.det L‖ = 1) (s : Set (Fin d → F)) : μ (L ⁻¹' s) = μ s := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl h =>
    have : (L : (Fin d → F) → _) = id := by funext x; exact Subsingleton.elim _ _
    rw [this]; rfl
  | inr h =>
    let i := Classical.choice h
    let u (j : Fin d) := if j = i then (LinearMap.det L)⁻¹ else 1
    let D := diagonal u
    have hu (j) : ‖u j‖ = 1 := by by_cases h : j=i <;> simp [u,h,hd]
    have hd' : D.det = (LinearMap.det L)⁻¹ := by simp [D,det_diagonal,u]
    have hn : LinearMap.det L ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
    have he : IsUnit (LinearMap.det (toLin' D)) := by
      rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin',hd']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hn)
    let e := (LinearMap.equivOfIsUnitDet he).toContinuousLinearEquiv.toContinuousAddEquiv
    have ef : (e : (Fin d → F) → _) = toLin' D :=
      funext (LinearMap.equivOfIsUnitDet_apply he)
    have he' : e ⁻¹' ball 0 1 = ball 0 1 := by
      rw [ef]
      ext x
      change toLin' (diagonal u) x ∈ ball 0 1 ↔ x ∈ ball 0 1
      simp only [mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one,diagEval,norm_mul,hu,one_mul]
    have hv : addEquivAddHaarChar e = 1 := by
      have h1 := addEquivAddHaarChar_smul_preimage μ (X:=ball 0 1) e
      rw [he',Measure.nnreal_smul_coe_apply] at h1
      apply ENNReal.coe_injective
      apply (ENNReal.mul_left_inj (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne).mp
      rw [h1,ENNReal.coe_one,one_mul]
    have h2 := addEquivAddHaarChar_smul_preimage μ (X:=e.symm ⁻¹' s) e
    rw [hv,one_smul] at h2
    have ht : e ⁻¹' (e.symm ⁻¹' s) = s := by ext; simp
    rw [ht] at h2
    have h3 : (D * LinearMap.toMatrix' L).det = 1 := by
      rw [det_mul,hd',LinearMap.det_toMatrix',inv_mul_cancel₀ hn]
    have hf := detOneVol μ _ h3 (e.symm ⁻¹' s)
    rw [toLin'_mul,Matrix.toLin'_toMatrix'] at hf
    change μ (L ⁻¹' (toLin' D ⁻¹' (e.symm ⁻¹' s))) = μ (e.symm ⁻¹' s) at hf
    rw [←ef,ht] at hf
    exact hf.trans h2.symm

theorem sameVol (L : (Fin d → F) →ₗ[F] (Fin d → F))
    (hu : 0 < ‖LinearMap.det L‖) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ A : (Fin d → F) →ₗ[F] (Fin d → F),
      ‖LinearMap.det A‖ = ‖LinearMap.det L‖ →
      ∀ s, μ (A ⁻¹' s) = c • μ s := by
  let e := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hu))
  let g := e.toContinuousLinearEquiv.toContinuousAddEquiv
  have he (x : Fin d → F) : e x = L x := LinearMap.equivOfIsUnitDet_apply _ _
  refine ⟨(addEquivAddHaarChar g)⁻¹,inv_pos.mpr (addEquivAddHaarChar_pos _),?_⟩
  intro A ha s
  have hv : LinearMap.det (e.symm.toLinearMap.comp L) = 1 := by
    have h : e.symm.toLinearMap.comp L = LinearMap.id :=
      LinearMap.ext fun x => by change e.symm (L x) = x; rw [←he,e.symm_apply_apply]
    rw [h,LinearMap.det_id]
  have hn : ‖LinearMap.det (e.symm.toLinearMap.comp A)‖ = 1 := by
    rw [LinearMap.det_comp,norm_mul,ha,← norm_mul,← LinearMap.det_comp,hv,norm_one]
  have hm : (e.symm.toLinearMap.comp A) ⁻¹' (g ⁻¹' s) = A ⁻¹' s := by
    ext x; change e (e.symm (A x)) ∈ s ↔ A x ∈ s; rw [e.apply_symm_apply]
  rw [←hm,unitVol μ _ hn]
  exact ((inv_smul_eq_iff₀ (addEquivAddHaarChar_pos g).ne').mpr
    (addEquivAddHaarChar_smul_preimage μ g).symm).symm
end Scaling

section Perturb
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] {d : ℕ}

theorem normClose {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V] {x y : V}
    (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h' : ‖x + -y‖ < max ‖x‖ ‖-y‖ := by
    rw [norm_neg,←sub_eq_add_neg]; exact h.trans_le (le_max_right ..)
  simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max h'

theorem detIsomLe (L : (Fin d → F) →ₗ[F] (Fin d → F)) (hi : ∀ x, ‖L x‖ = ‖x‖) :
    ‖LinearMap.det L‖ ≤ 1 := by
  rw [← LinearMap.det_toMatrix',Matrix.det_apply']
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro σ _
  have hs : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [norm_mul,hs,one_mul,norm_prod]
  refine prod_le_one₀ (fun i _ => norm_nonneg _) ?_
  intro i _
  rw [LinearMap.toMatrix'_apply]
  exact (norm_le_pi_norm _ _).trans (by rw [hi,Pi.norm_single,norm_one])

theorem detIsom (L : (Fin d → F) →ₗ[F] (Fin d → F)) (hi : ∀ x, ‖L x‖ = ‖x‖) :
    ‖LinearMap.det L‖ = 1 := by
  have hinj : Function.Injective L := by
    intro x y h
    have hv := hi (x-y)
    rw [map_sub,h,sub_self,norm_zero] at hv
    exact sub_eq_zero.mp (norm_eq_zero.mp hv.symm)
  let e := LinearEquiv.ofBijective L ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  have hl : e.symm.toLinearMap.comp L = LinearMap.id := LinearMap.ext e.symm_apply_apply
  have hi' : ∀ x, ‖e.symm.toLinearMap x‖ = ‖x‖ := by
    intro x
    have h := hi (e.symm x)
    change ‖e (e.symm x)‖ = ‖e.symm x‖ at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  refine le_antisymm (detIsomLe L hi) ?_
  have hm := mul_le_mul_of_nonneg_right (detIsomLe _ hi') (norm_nonneg (LinearMap.det L))
  rwa [← norm_mul,← LinearMap.det_comp,hl,LinearMap.det_id,norm_one,one_mul] at hm

theorem perturb [CompleteSpace F] (A B : (Fin d → F) →L[F] (Fin d → F)) {u K ε : ℝ}
    (hu : 0 < u) (hdet : ‖LinearMap.det A.toLinearMap‖ = u)
    (hb : ∀ E : (Fin d → F) ≃L[F] (Fin d → F), E.toContinuousLinearMap = A →
      ‖E.symm.toContinuousLinearMap‖ ≤ K)
    (hε : ‖B-A‖ ≤ ε) (hK : 0 ≤ K) (h : K*ε < 1) :
    ‖LinearMap.det B.toLinearMap‖ = u := by
  have hn : LinearMap.det A.toLinearMap ≠ 0 := norm_pos_iff.mp (hdet.symm ▸ hu)
  let E := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hn)).toContinuousLinearEquiv
  have he : E.toContinuousLinearMap = A := ContinuousLinearMap.ext (LinearMap.equivOfIsUnitDet_apply _)
  let L := E.symm.toLinearMap.comp B.toLinearMap
  have hi (x) : ‖L x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    apply normClose
    have hg : L x-x = E.symm.toContinuousLinearMap ((B-A) x) := by
      change E.symm (B x)-x = E.symm (B x-A x)
      rw [map_sub,←he];simp
    rw [hg]
    calc
      _ ≤ ‖E.symm.toContinuousLinearMap‖ * ‖(B-A) x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K*(ε*‖x‖) := mul_le_mul (hb E he) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hε (norm_nonneg _))) (norm_nonneg _) hK
      _ < ‖x‖ := by
        rw [←mul_assoc]; exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) h
  have hm : A.toLinearMap.comp L = B.toLinearMap := by
    apply LinearMap.ext; intro x
    change A (E.symm (B x)) = B x
    rw [← he]; simp
  rw [←hm,LinearMap.det_comp,norm_mul,detIsom L hi,mul_one,hdet]
end Perturb

theorem localBalls {V : Type} [MetricSpace V] [SecondCountableTopology V]
    [IsUltrametricDist V] [MeasurableSpace V] [BorelSpace V]
    (μ ν : Measure V) [IsFiniteMeasure μ]
    (h : ∀ x : V, ∃ r > 0, ∀ δ : ℝ, 0 < δ → δ ≤ r → μ (ball x δ) = ν (ball x δ)) :
    μ = ν := by
  let S : Set (Set V) := {s | μ s = ν s ∧ ∃ x r, s = ball x r}
  have ho : ∀ u ∈ S, IsOpen u := by
    rintro u ⟨_,x,r,rfl⟩; exact isOpen_ball
  have hc (x : V) (u : Set V) (hx : x ∈ u) (hu : IsOpen u) : ∃ v ∈ S, x ∈ v ∧ v ⊆ u := by
    obtain ⟨r,hr,hh⟩ := h x
    obtain ⟨t,ht,ht'⟩ := Metric.isOpen_iff.mp hu x hx
    have hrt := lt_min hr ht
    exact ⟨ball x (min r t),⟨hh _ hrt (min_le_left ..),x,_,rfl⟩,
      mem_ball_self hrt,(ball_subset_ball (min_le_right ..)).trans ht'⟩
  have hs := TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ho hc
  have hm := hs.borel_eq_generateFrom
  rw [← BorelSpace.measurable_eq] at hm
  have hp : IsPiSystem S := by
    rintro s hs t ht hne
    obtain ⟨x,r,rfl⟩ := hs.2
    obtain ⟨y,u,rfl⟩ := ht.2
    rcases IsUltrametricDist.ball_subset_trichotomy x y r u with h|h|h
    · rwa [Set.inter_eq_left.mpr h]
    · rwa [Set.inter_eq_right.mpr h]
    exact (Set.not_disjoint_iff_nonempty_inter.mpr hne h).elim
  obtain ⟨T,ht,hsub,hU⟩ := TopologicalSpace.isOpen_sUnion_countable S ho
  have hcov : ⋃₀ T = Set.univ := by
    rw [hU,Set.eq_univ_iff_forall]
    intro x
    obtain ⟨v,hv,hx,_⟩ := hc x Set.univ (Set.mem_univ _) isOpen_univ
    exact Set.mem_sUnion.mpr ⟨v,hv,hx⟩
  refine Measure.ext_of_generateFrom_of_cover hm ht hp hcov (fun t _ => measure_ne_top μ t)
    ?_ (fun t ht => (hsub ht).1)
  intro t ht s hs
  by_cases hi : (s ∩ t).Nonempty
  · exact (hp s hs t (hsub ht) hi).1
  · simp [Set.not_nonempty_iff_eq_empty.mp hi]

section LocalAnalysis
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {d : ℕ} {f : (Fin d → F) → (Fin d → F)} {X : Set (Fin d → F)}

theorem preimageLocal (hf : Continuous f) (hX : IsCompact X) (hXo : IsOpen X)
    {x : Fin d → F} (hx : x ∈ X) (h1 : ∀ z ∈ X, f z = f x → z = x)
    (L : (Fin d → F) →L[F] (Fin d → F)) (hd : HasFDerivAt f L x)
    (hdet : LinearMap.det L.toLinearMap ≠ 0) :
    ∃ r > 0, ∀ δ : ℝ, 0 < δ → δ ≤ r →
      f ⁻¹' ball (f x) δ ∩ X = (fun z => z + -x) ⁻¹' (L ⁻¹' ball 0 δ) := by
  let e := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)).toContinuousLinearEquiv
  have he (z) : e z = L z := LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hdet) z
  let N := ‖e.symm.toContinuousLinearMap‖
  have hn : 0 ≤ N := norm_nonneg _
  have hlim : ∀ᶠ z in 𝓝 x, z ∈ X ∧ ‖f z-f x‖ = ‖L (z-x)‖ := by
    filter_upwards [hXo.mem_nhds hx,hd.isLittleO.bound
      (show 0 < (N+1)⁻¹ by positivity)] with z hz h
    refine ⟨hz,?_⟩
    by_cases hzx : z = x
    · simp [hzx]
    apply normClose
    have hl : ‖z-x‖ ≤ N * ‖L (z-x)‖ := by
      have hb := e.symm.toContinuousLinearMap.le_opNorm (e (z-x))
      rw [ContinuousLinearEquiv.coe_coe,e.symm_apply_apply,he] at hb
      exact hb
    have hp : 0 < ‖L (z-x)‖ := by
      rw [←he,norm_pos_iff,ne_eq,map_eq_zero_iff _ e.injective,sub_eq_zero]
      exact hzx
    exact h.trans_lt ((inv_mul_lt_iff₀ (by positivity : 0 < N+1)).mpr (by nlinarith))
  obtain ⟨t,ht,ht'⟩ := Metric.eventually_nhds_iff.mp hlim
  have hc := ((hX.diff (isOpen_ball (x:=x) (ε:=t))).image hf).isClosed
  have hout : f x ∈ (f '' (X \ ball x t))ᶜ := by
    rintro ⟨z,⟨hz,hz'⟩,hzx⟩
    exact hz' ((h1 z hz hzx).symm ▸ mem_ball_self ht)
  have hd' : ∀ᶠ y in 𝓝 0, ‖e.symm y‖ < t := by
    exact e.symm.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using ht : ‖e.symm 0‖ < t))
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp hd'
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hc.isOpen_compl (f x) hout
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro δ _ hδ
  ext z
  change (dist (f z) (f x) < δ ∧ z ∈ X) ↔ dist (L (z + -x)) 0 < δ
  rw [dist_zero_right,← sub_eq_add_neg]
  constructor
  · rintro ⟨h,hz⟩
    have hu := hr' (show f z ∈ ball (f x) r from lt_of_lt_of_le h (hδ.trans (min_le_left ..)))
    have hzt : dist z x < t := by
      by_contra h'
      exact hu ⟨z,⟨hz,h'⟩,rfl⟩
    rw [←(ht' hzt).2,← dist_eq_norm]
    exact h
  intro h
  have hzt : dist z x < t := by
    have hl : dist (e (z-x)) 0 < s := by
      rw [dist_zero_right,he]; exact lt_of_lt_of_le h (hδ.trans (min_le_right ..))
    have hh := hs' hl
    rw [e.symm_apply_apply,← dist_eq_norm] at hh
    exact hh
  rw [dist_eq_norm,(ht' hzt).2]
  exact ⟨h,(ht' hzt).1⟩
end LocalAnalysis

theorem haarChange {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {d : ℕ}
    {f : (Fin d → F) → (Fin d → F)} {X S Y : Set (Fin d → F)}
    (hX : IsCompact X) (hXo : IsOpen X) (hx0 : 0 ∈ X)
    (hY : IsClopen Y) (hS : IsCompact S) (hSY : S ⊆ Y)
    (h1 : ∀ y ∈ Y, ∃! x, x ∈ X ∧ f x = y) (hf : Continuous f)
    (D : (Fin d → F) → ((Fin d → F) →L[F] (Fin d → F)))
    (hd : ∀ x ∈ X, HasStrictFDerivAt f (D x) x)
    {u : ℝ} (hu : 0 < u) (hn : ∀ x ∈ X, ‖LinearMap.det (D x).toLinearMap‖ = u)
    (μ : Measure (Fin d → F)) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ Measure.map f (μ.restrict (X ∩ f ⁻¹' S)) = c • μ.restrict S := by
  obtain ⟨c,hc,hscale⟩ := sameVol μ (D 0).toLinearMap ((hn _ hx0).symm ▸ hu)
  refine ⟨c,hc,?_⟩
  have : IsFiniteMeasure (μ.restrict X) := isFiniteMeasure_restrict.mpr hX.measure_lt_top.ne
  have he : ((μ.restrict X).map f).restrict Y = c • μ.restrict Y := by
    apply localBalls
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨x,⟨hx,rfl⟩,hx'⟩ := h1 y hy
      have hnz : LinearMap.det (D x).toLinearMap ≠ 0 := norm_pos_iff.mp ((hn _ hx).symm ▸ hu)
      obtain ⟨r,hr,he⟩ := preimageLocal hf hX hXo hx (fun z hz e => hx' z ⟨hz,e⟩)
        (D x) (hd x hx).hasFDerivAt hnz
      obtain ⟨t,ht,ht'⟩ := Metric.isOpen_iff.mp hY.isOpen _ hy
      refine ⟨min r t,lt_min hr ht,?_⟩
      intro δ hδ hδ'
      have hs : ball (f x) δ ⊆ Y := (ball_subset_ball (hδ'.trans (min_le_right ..))).trans ht'
      have hc0 : μ (ball 0 δ) = μ (ball (f x) δ) := by
        have hv : (fun z => z + -f x) ⁻¹' ball 0 δ = ball (f x) δ := by
          ext; simp [dist_eq_norm,sub_eq_add_neg]
        rw [←hv,measure_preimage_add_right]
      rw [smul_apply,Measure.restrict_apply measurableSet_ball,
        Measure.restrict_apply measurableSet_ball,Set.inter_eq_left.mpr hs,
        Measure.map_apply hf.measurable measurableSet_ball,
        Measure.restrict_apply (hf.measurable measurableSet_ball),
        he δ hδ (hδ'.trans (min_le_left ..)),measure_preimage_add_right,
        show μ ((D x) ⁻¹' ball 0 δ) = c • μ (ball 0 δ) from
          hscale (D x).toLinearMap ((hn x hx).trans (hn _ hx0).symm) _,hc0]
    · obtain ⟨t,ht,ht'⟩ := Metric.isOpen_iff.mp hY.isClosed.isOpen_compl y hy
      refine ⟨t,ht,?_⟩
      intro δ _ hδ
      have he : ball y δ ∩ Y = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ h => ht' (ball_subset_ball hδ h.1) h.2)
      simp [Measure.restrict_apply measurableSet_ball,he]
  have h := congrArg (fun m : Measure (Fin d → F) => m.restrict S) he
  rw [Measure.restrict_restrict hS.measurableSet,Measure.restrict_smul,
    Measure.restrict_restrict hS.measurableSet,Set.inter_eq_left.mpr hSY,
    Measure.restrict_map hf.measurable hS.measurableSet,
    Measure.restrict_restrict (hf.measurable hS.measurableSet),Set.inter_comm] at h
  exact h

theorem fixed {V : Type} [NormedAddCommGroup V] [CompleteSpace V] [IsUltrametricDist V]
    {X Y : Set V} {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : b ≤ R) (h : a*b < 1)
    (hX : IsClosed X) (h0 : (0:V) ∈ X) (hY : Y = {y | ‖y‖ ≤ R})
    (T inv err : V → V)
    (he : ∀ x ∈ X, ‖err x‖ ≤ b ∧ ∀ z ∈ X, ‖err x-err z‖ ≤ b*‖x-z‖)
    (hi : ∀ y ∈ Y, inv y ∈ X ∧ T (inv y)=y ∧ (∀ x ∈ X, T x=y → inv y=x) ∧
      ∀ z ∈ Y, ‖inv y-inv z‖ ≤ a*‖y-z‖) :
    ∀ y ∈ Y, ∃! x, x ∈ X ∧ T x + err x = y := by
  subst Y
  intro y hy
  have hsub (x) (hx : x ∈ X) : ‖y-err x‖ ≤ R := diff_le hy ((he _ hx).1.trans hR)
  let g : X → X := fun x => ⟨inv (y-err x), (hi _ (hsub x x.property)).1⟩
  have hcont : ContractingWith (⟨a*b,mul_nonneg ha hb⟩ : ℝ≥0) g := by
    refine ⟨h,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    change dist (inv (y-err x)) (inv (y-err z)) ≤ a*b*dist (x:V) (z:V)
    rw [dist_eq_norm,dist_eq_norm,mul_assoc]
    have hdist : ‖y-err x-(y-err z)‖ = ‖err x-err z‖ := by
      rw [show y-err x-(y-err z) = -(err x-err z) by abel,norm_neg]
    refine ((hi _ (hsub x x.property)).2.2.2 _ (hsub z z.property)).trans ?_
    rw [hdist]
    exact mul_le_mul_of_nonneg_left ((he _ x.property).2 _ z.property) ha
  have : Nonempty X := ⟨⟨0,h0⟩⟩
  have : CompleteSpace X := hX.completeSpace_coe
  let p := ContractingWith.fixedPoint g hcont
  have hp : inv (y-err p) = (p:V) := congrArg Subtype.val hcont.fixedPoint_isFixedPt
  refine ⟨p,⟨p.property,?_⟩,?_⟩
  · have ht := (hi _ (hsub p p.property)).2.1
    rw [hp] at ht
    exact eq_sub_iff_add_eq.mp ht
  rintro z ⟨hz,heq⟩
  have hs : Function.IsFixedPt g ⟨z,hz⟩ :=
    Subtype.ext ((hi _ (hsub z hz)).2.2.1 z hz (eq_sub_iff_add_eq.mpr heq))
  exact congrArg Subtype.val (hcont.fixedPoint_unique hs)

theorem chooseSize {q M K : ℝ} (hq : 1 < q) (hM : 1 ≤ M) (hk : 1 ≤ K) :
    ∃ C : ℕ, ∀ n R : ℕ, (n+1)/2+C ≤ R →
      let a := M*q^((n:ℝ)/2)
      let ε := M*q^(-(R:ℝ))
      a*ε < 1 ∧ ∀ u : ℝ, q^(-((n:ℝ)/2))/M ≤ u → K/u*ε < 1 := by
  have hm : 0 < M := by linarith
  have hq0 : 0 < q := by linarith
  have hk0 : 0 < K := by linarith
  obtain ⟨C,hC⟩ := pow_unbounded_of_one_lt (K*M*M) hq
  refine ⟨C,?_⟩
  intro n R hR a ε
  have he : (C:ℝ)+(n:ℝ)/2 ≤ R := by
    have h : 2*C+n ≤ 2*R := by omega
    have h' : (2:ℝ)*C+n ≤ 2*R := by exact_mod_cast h
    linarith
  have hlt : K*a*ε < 1 := by
    have hl := mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hq0 ((n:ℝ)/2))
    rw [←Real.rpow_natCast,←Real.rpow_add hq0] at hl
    have ht := hl.trans_le (Real.rpow_le_rpow_of_exponent_le hq.le he)
    unfold a ε
    rw [Real.rpow_neg hq0.le]
    calc
      _ = K*M*M*q^((n:ℝ)/2) / q^(R:ℝ) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr ht
  have ha : 0 < a := by unfold a; positivity
  have hε : 0 ≤ ε := by unfold ε; positivity
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha.le hk) hε) hlt,?_⟩
  intro u hu
  have h : a⁻¹ ≤ u := by
    simpa [a,Real.rpow_neg hq0.le,div_eq_mul_inv,mul_comm] using hu
  have h1 : u⁻¹ ≤ a := (inv_le_comm₀ ((inv_pos.mpr ha).trans_le h) ha).mpr h
  rw [div_eq_mul_inv]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 hk0.le) hε) hlt

theorem h8 : (∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
      [ProperSpace F] [MeasurableSpace F] [BorelSpace F] (d : ℕ) (q M : ℝ),
      let E := Fin d → F
      let X := {x : E | ‖x‖ ≤ 1}
      1<q → 1≤M → ∀ B : ℝ, 1≤B →
      ∃ C : ℕ, ∀ (n R : ℕ), (n+1)/2+C ≤ R →
      ∀ (S : Set E) (T inv err : E → E) (u : ℝ),
      let r := q^(-(R:ℝ))
      let f := fun x => T x + err x
      let ball := {y : E | ‖y‖ ≤ max B M*r}
      IsCompact S → (∀ y ∈ S, ‖y‖ ≤ B*r) →
      (∀ x ∈ X, ‖err x‖ ≤ M*r ∧ ∀ z ∈ X, ‖err x-err z‖ ≤ M*r*‖x-z‖) →
      (∀ y ∈ ball, inv y ∈ X ∧ T (inv y)=y ∧
        (∀ x ∈ X, T x=y → inv y=x) ∧
        ∀ z ∈ ball, ‖inv y-inv z‖ ≤ M*q^((n:ℝ)/2)*‖y-z‖) →
      Continuous f → q^(-((n:ℝ)/2))/M ≤ u →
      (∀ x ∈ X, HasStrictFDerivAt f (fderiv F f x) x ∧
        ‖LinearMap.det (fderiv F T x).toLinearMap‖=u ∧
        ‖fderiv F T x‖ ≤ M ∧ ‖fderiv F f x-fderiv F T x‖ ≤ M*r) →
      (∀ y ∈ S, ∃! x, x ∈ X ∧ f x=y) ∧
      (∀ x ∈ X, ‖LinearMap.det (fderiv F f x).toLinearMap‖=u) ∧
      ∀ (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
        ∃ c : NNReal, 0<c ∧
          MeasureTheory.Measure.map f (μ.restrict (X ∩ f ⁻¹' S)) = c • μ.restrict S) := by
  intro F _ _ _ _ _ _ d q M E X hq hM B hB
  obtain ⟨K,hK,hk⟩ := h4 F d M hM
  obtain ⟨C,hC⟩ := chooseSize hq hM hK
  refine ⟨C,?_⟩
  intro n R hR S T inv err u r f Y hs hS herr hi hf hu hd
  have hm : 0 < M := by linarith
  have hq0 : 0 < q := by linarith
  have hb : 0 < B := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hX : X = closedBall 0 1 := by ext; simp [X]
  have hXk : IsCompact X := hX.symm ▸ isCompact_closedBall _ _
  have hx0 : (0:E) ∈ X := by simp [X]
  have hXo : IsOpen X := by rw [hX]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hy : IsClopen Y := by
    rw [show Y = closedBall (0:E) (max B M*r) by ext; simp [Y]]
    exact IsUltrametricDist.isClopen_closedBall _ (by positivity)
  have hsy : S ⊆ Y := fun y h => (hS y h).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  have hfix : ∀ y ∈ Y, ∃! x, x ∈ X ∧ f x = y :=
    fixed (by positivity : 0 ≤ M*q^((n:ℝ)/2)) (by positivity : 0 ≤ M*r)
      (mul_le_mul_of_nonneg_right (le_max_right B _) hr.le) (hC n R hR).1
      hXk.isClosed hx0 rfl T inv err herr hi
  have hdet (x) (hx : x ∈ X) : ‖LinearMap.det (fderiv F f x).toLinearMap‖ = u := by
    obtain ⟨_,hdx,hnx,hex⟩ := hd x hx
    refine perturb _ _ hu0 hdx ?_ hex (by positivity) ((hC n R hR).2 u hu)
    intro A hA
    have ht : ‖LinearMap.det A.toLinearMap‖ = u := by
      change ‖LinearMap.det A.toContinuousLinearMap.toLinearMap‖ = _
      rwa [hA]
    rw [←ht]
    exact hk A (by rw [hA];exact hnx)
  exact ⟨fun y h => hfix y (hsy h),hdet,
    haarChange hXk hXo hx0 hy hs hsy hfix hf (fderiv F f) (fun x hx => (hd x hx).1) hu0 hdet⟩

end U05HC

theorem Conjectures.EdgePublic.HcIntermediateScaleNonnegativeRadius : (by
  classical
  exact ((∀ (G : Type) [Group G] (t k x m : G) (a : G ≃* G) (X I U : Subgroup G)
      (r : ℕ) (v : Fin r → G → ℝ) (l : Fin r → ℕ) (C L R : ℝ)
      (p F : G → G) (f : G → ℂ),
      let w := fun h => t*a.symm h*t⁻¹
      let z := a (t⁻¹*(k⁻¹*x*k)*t)
      0 ≤ R → 2*R ≤ L → C ≤ R → (∀ i, 0 < l i) →
      (∀ h ∈ X, ∀ i, (l i:ℝ)*(L-R) ≤ v i (w h)) →
      (∀ h ∈ X, (∀ i, C ≤ v i (w h)) → w h ∈ I) →
      (∀ h ∈ X, h⁻¹*z*h = p h * F h ∧ a.symm (p h)*m⁻¹ ∈ U) →
      (∀ u ∈ U, ∀ y, f (u*y)=f y) →
      (w '' (X:Set G) ⊆ I) ∧ ∀ h ∈ X,
        t⁻¹*((k*w h)⁻¹*x*(k*w h))*t = a.symm (h⁻¹*z*h) ∧
        f (t⁻¹*((k*w h)⁻¹*x*(k*w h))*t)=f (m*a.symm (F h))) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
      (r s : ℕ) (C δ : ℝ) (h : ℕ → (Fin r → F) → (Fin s → F))
      (b : ℕ → F) (X : Set (Fin r → F)),
      0 ≤ C → 0 ≤ δ → (∀ n, ‖b n‖ ≤ δ) →
      (∀ n, ∀ x ∈ X, ‖h n x‖ ≤ C ∧ ∀ y ∈ X, ‖h n x-h n y‖ ≤ C*‖x-y‖) →
      (∀ x ∈ X, Summable (fun n => b n • h n x)) →
      let E := fun x => ∑' n, b n • h n x
      ∀ x ∈ X, ‖E x‖ ≤ C*δ ∧ ∀ y ∈ X, ‖E x-E y‖ ≤ C*δ*‖x-y‖) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
      (r d : ℕ) (w : Fin r → F) (a : Fin d → F) (ι : (Fin d → F) →ₗ[F] (Fin r → F))
      (g : (Fin d → F) → (Fin r → F)),
      let X := Fin d → F
      let Y := Fin r → F
      let A := fun x : X => fun i => a i * x i
      let W := fun y : Y => fun j => w j * y j
      Function.Injective ι → (∀ x, ι (A x)=W (ι x)) →
      HasStrictFDerivAt g ι.toContinuousLinearMap 0 → g 0=0 →
      ∃ p : Y →ₗ[F] X, (∀ x, p (ι x)=x) ∧ (∀ y, p (W y)=A (p y)) ∧
        HasStrictFDerivAt (fun x => p (g x)) (ContinuousLinearMap.id F X) 0 ∧
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧
          Set.BijOn (fun x => p (g x)) U V) ∧
    (∀ (F : Type) [NontriviallyNormedField F] (r : ℕ) (M : ℝ),
      1 ≤ M → ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : (Fin r → F) ≃L[F] (Fin r → F)),
        ‖A.toContinuousLinearMap‖ ≤ M →
        ‖A.symm.toContinuousLinearMap‖ ≤ C / ‖LinearMap.det A.toLinearMap‖) ∧
    (∀ (F : Type) [NontriviallyNormedField F] (r j : ℕ) (π c : F)
      (d k : Fin r → ℕ),
      0<‖π‖ → ‖π‖<1 → 0<j → (∀ i, 0<d i) → c ≠ 0 →
      π^(∑ i, d i*k i)*c=π^j*c →
      (∑ i, d i*k i)=j ∧
      ((∃ i, j ≤ d i ∧ 0 < k i) → ∃ i, d i=j ∧ k i=1 ∧ ∀ l, l≠i → k l=0)) ∧
    (∀ (r : ℕ) (b : Fin r → ℝ) (n C : ℝ),
      0 ≤ C → (∑ i, b i) ≤ n/2+C → (∀ i, -C ≤ b i) →
        (∑ i, max 0 (b i)) ≤ n/2+(r+1)*C) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (r d : ℕ) (q M : ℝ), 1 < q → 1 ≤ M →
      let V := Fin d → F
      let E := Fin r → V
      ∃ C : ℝ, 1≤C ∧ ∀ (A : Fin r → V ≃L[F] V)
        (B : Fin r → E → V) (b : Fin r → ℝ),
        let T := fun x : E => fun j => A j (x j)+B j x
        (∀ j, 0 ≤ b j ∧ ‖(A j).symm.toContinuousLinearMap‖ ≤ M*q^(b j) ∧ B j 0=0) →
        (∀ j x y, (∀ i, i < j → x i=y i) → B j x=B j y) →
        (∀ j x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖B j x-B j y‖ ≤ M*‖x-y‖) →
        ∃ inv : E → E, Function.LeftInverse inv T ∧ Function.RightInverse inv T ∧
          ∀ y z, C*q^(∑ j, b j)*‖y‖ < 1 → C*q^(∑ j, b j)*‖z‖ < 1 →
          ‖inv y‖ < 1 ∧ ∀ j, ‖inv y j - inv z j‖ ≤
            C*q^(∑ i ∈ Finset.univ.filter (fun i => i ≤ j), b i)*‖y-z‖) ∧
    ∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
      [ProperSpace F] [MeasurableSpace F] [BorelSpace F] (d : ℕ) (q M : ℝ),
      let E := Fin d → F
      let X := {x : E | ‖x‖ ≤ 1}
      1<q → 1≤M → ∀ B : ℝ, 1≤B →
      ∃ C : ℕ, ∀ (n R : ℕ), (n+1)/2+C ≤ R →
      ∀ (S : Set E) (T inv err : E → E) (u : ℝ),
      let r := q^(-(R:ℝ))
      let f := fun x => T x + err x
      let ball := {y : E | ‖y‖ ≤ max B M*r}
      IsCompact S → (∀ y ∈ S, ‖y‖ ≤ B*r) →
      (∀ x ∈ X, ‖err x‖ ≤ M*r ∧ ∀ z ∈ X, ‖err x-err z‖ ≤ M*r*‖x-z‖) →
      (∀ y ∈ ball, inv y ∈ X ∧ T (inv y)=y ∧
        (∀ x ∈ X, T x=y → inv y=x) ∧
        ∀ z ∈ ball, ‖inv y-inv z‖ ≤ M*q^((n:ℝ)/2)*‖y-z‖) →
      Continuous f → q^(-((n:ℝ)/2))/M ≤ u →
      (∀ x ∈ X, HasStrictFDerivAt f (fderiv F f x) x ∧
        ‖LinearMap.det (fderiv F T x).toLinearMap‖=u ∧
        ‖fderiv F T x‖ ≤ M ∧ ‖fderiv F f x-fderiv F T x‖ ≤ M*r) →
      (∀ y ∈ S, ∃! x, x ∈ X ∧ f x=y) ∧
      (∀ x ∈ X, ‖LinearMap.det (fderiv F f x).toLinearMap‖=u) ∧
      ∀ (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
        ∃ c : NNReal, 0<c ∧
          MeasureTheory.Measure.map f (μ.restrict (X ∩ f ⁻¹' S)) = c • μ.restrict S)) := by
  exact ⟨U05HC.h1,U05HC.h2,U05HC.h3,U05HC.h4,U05HC.h5,U05HC.h6,U05HC.h7,U05HC.h8⟩
