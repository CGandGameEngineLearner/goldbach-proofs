import Conjectures.Langlands.LocalRamifiedUnitaryIntertwiningHigherRankV4.Covariance

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
variable {k K : Type} [Field k] [Field K] [Algebra (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {m n : ℕ}

variable {w t : bigU σ n} {l : ℕ}

set_option maxHeartbeats 3800000 in
theorem pivot_far (hi : Function.Involutive σ) (g : bigU σ n)
    {j : Fin (n+2)} (hj : j.rev ≠ j) (ha : g.val.val (far n) j ≠ 0) :
    ∃ u : unip σ n, (∀ i, u.val.val.val i (far n) = g.val.val i j / g.val.val (far n) j) ∧
      ∀ i, i ≠ far n → ((u⁻¹).val * g).val.val i j = 0 := by
  let a := g.val.val (far n) j
  let v := fun i => g.val.val i j / a
  have hf : v (far n) = 1 := div_self ha
  have hz : pairing σ v v = 0 := by
    have h := gram_big g j j
    rw [pin,ite_eq_right hj] at h
    simp only [pairing,v,map_div₀,div_mul_div_comm,← Finset.sum_div]
    unfold pairing at h
    rw [h,zero_div]
  rw [pair3,hf,map_one,mul_one,one_mul] at hz
  obtain ⟨u,hx,hz⟩ := make_root hi _ _ hz
  have hc (i) : u.val.val.val i (far n) = v i := by
    rcases cases3 i with rfl | rfl | ⟨i,rfl⟩
    · exact hz
    · rw [radical_diag,hf]
    · exact congrFun hx i
  refine ⟨u,hc,fun i hi => ?_⟩
  have hc' (i) : g.val.val i j = u.val.val.val i (far n) * a := by
    rw [hc]; exact (div_mul_cancel₀ _ ha).symm
  change ((u.val⁻¹).val.val * g.val.val) i j = 0
  rw [Matrix.mul_apply]
  simp only [hc',← mul_assoc,← Finset.sum_mul,← Matrix.mul_apply,
    show (u.val⁻¹).val.val * u.val.val.val = 1 from u.val.val.inv_val,Matrix.one_apply_ne hi,zero_mul]

set_option maxHeartbeats 3800000 in
theorem pivot_open (hi : Function.Involutive σ) (hw : Flip w) (g : bigU σ n)
    (h : (g⁻¹).val.val (far n) 0 ≠ 0) :
    ∃ p ∈ parabolic σ n, ∃ u : unip σ n, g = p * (w * u.val) := by
  obtain ⟨u,_,hu⟩ := pivot_far hi g⁻¹ (by rw [zero_rev]; exact far_ne_zero _) h
  let p := w*((u⁻¹).val*g⁻¹)
  have hp : p ∈ parabolic σ n := by
    apply Subgroup.subset_closure
    intro i hi
    have hn : swapEnds n i ≠ far n := by
      rw [← swap_zero]
      exact fun e => Nat.ne_of_gt hi (congrArg Fin.val ((swapEnds n).injective e))
    change (w.val.val * ((u⁻¹).val*g⁻¹).val.val) i 0 = 0
    rw [Matrix.mul_apply]
    simpa only [hw.entry,pin,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] using hu _ hn
  refine ⟨p⁻¹,(parabolic _ _).inv_mem hp,u⁻¹,?_⟩
  unfold p
  group

variable [Fintype k] [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]

set_option maxHeartbeats 3800000 in
theorem split_near (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hl : 2 ≤ l) {g : bigU σ n}
    (hg : g ∈ congruence σ n (tpow k K l)) :
    ∃ u ∈ rootLevel σ n l, ∃ b ∈ congruence σ n (tpow k K l),
      (∀ i, i ≠ far n → b.val.val i (far n) = 0) ∧ g = u.val*b := by
  have hr : (tpow k K l)⁻¹ ∉ ints k K := by
    intro h
    exact tpow_proper hdeg σ hσ ((tpow_dvd (show 1 ≤ l by omega)).trans
      ⟨_,h,(mul_inv_cancel₀ (tpow_ne k K l)).symm⟩)
  have h := perturb_unit hdeg σ hσ hr (hg.2.diag (far n)) one_ne_zero
    (by rw [inv_one]; exact Subring.one_mem _)
  rw [add_comm,sub_add_cancel] at h
  obtain ⟨u,hc,hu⟩ := pivot_far (aut_involutive hdeg σ) g
    (by rw [far_rev];exact zero_ne_far _) h.1
  have hh (i) (hi : i ≠ far n) : AtDepth k l (u.val.val.val i (far n)) := by
    rw [hc,div_eq_mul_inv]
    exact (hg.2.off hi).mul h.2
  have hm : u ∈ rootLevel σ n l :=
    (at_root (aut_involutive hdeg σ) _ _).mpr ⟨fun i => hh _ (mid_ne_far i),hh _ (zero_ne_far n)⟩
  refine ⟨u,hm,_,(congruence _ _ _).mul_mem ((congruence _ _ _).inv_mem
    (show u.val ∈ congruence σ n (tpow k K l) from hm)) hg,hu,?_⟩
  simp

set_option maxHeartbeats 3800000 in
theorem dense_cell (ho : Fintype.card k % 2 = 1)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w) (hl : 2 ≤ l) (g : bigU σ n) :
    ∃ b ∈ congruence σ n (tpow k K l), ∃ p ∈ parabolic σ n,
      ∃ u : unip σ n, g*b = p * (w * u.val) := by
  let L := congruence σ n (tpow k K l)
  have hi := aut_involutive hdeg σ
  by_cases hz : (g⁻¹).val.val (far n) 0 ≠ 0
  · exact ⟨1,L.one_mem,by rw [mul_one];exact pivot_open hi hw g hz⟩
  push Not at hz
  suffices ∃ u ∈ rootLevel σ n l, centerEntry u * (g⁻¹).val.val 0 0 +
      ∑ i : Fin n, -σ (horizontal u i.rev) * (g⁻¹).val.val (mid n i) 0 ≠ 0 by
    obtain ⟨u,hu,hh⟩ := this
    have hc : u.val ∈ L := hu
    have hb : w*u.val*w⁻¹ ∈ L :=
      ⟨(bigK _ _).mul_mem ((bigK _ _).mul_mem hw.compact hc.1)
        ((bigK _ _).inv_mem hw.compact),hc.2.conjugate hw.compact⟩
    refine ⟨_,L.inv_mem hb,pivot_open hi hw _ ?_⟩
    rw [mul_inv_rev,inv_inv]
    change ((w*u.val*w⁻¹).val.val * (g⁻¹).val.val) _ _ ≠ 0
    rw [Matrix.mul_apply,sum3,hz,mul_zero,add_zero]
    simp only [hw.conj_entry,swap_far,swap_zero,swap_mid,top_entry hi]
    exact hh
  by_cases ha : (g⁻¹).val.val 0 0 = 0
  · have hn : ∃ i : Fin n, (g⁻¹).val.val (mid n i) 0 ≠ 0 := by
      by_contra! h
      have hk : (g.val.val * (g⁻¹).val.val) 0 0 = 1 := by rw [show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv,Matrix.one_apply_eq]
      simp only [Matrix.mul_apply,sum3,ha,h,hz,mul_zero,Finset.sum_const_zero,add_zero] at hk
      exact zero_ne_one hk
    obtain ⟨i,hi'⟩ := hn
    let x := fun j : Fin n => if j = i.rev then tpow k K l else 0
    have hx (j) : AtDepth k l (x j) := by
      unfold x
      split
      · exact Deep.self _
      · exact Deep.zero _
    obtain ⟨u,hu,hz'⟩ := make_root hi x (-correction σ x) (by
      rw [map_neg,correction_fixed hi,← twice_correction ho];ring)
    refine ⟨u,(at_root hi u l).mpr ?_,?_⟩
    · rw [hu,hz']
      exact ⟨hx,(deep_shrink (by omega) (correction_depth ho σ hl hx)).neg⟩
    · rw [ha,mul_zero,zero_add,hu,Finset.sum_eq_single i]
      · rw [show x i.rev = tpow k K l from if_pos rfl,tpow_fixed]
        exact mul_ne_zero (neg_ne_zero.mpr (tpow_ne _ _ _)) hi'
      · intro j _ hj
        simp [x,Fin.rev_inj,hj]
      · simp
  · obtain ⟨b,hb,hbn,hbs,_⟩ := primitive_trace hdeg σ hσ
    obtain ⟨u,hu,hz'⟩ := make_root hi (0 : Fin n → K) (tpow k K l*b)
      (by simp [pairing,map_mul,tpow_fixed,hbs])
    refine ⟨u,(at_root hi u l).mpr ?_,?_⟩
    · rw [hu,hz']
      exact ⟨fun _ => Deep.zero _,⟨b,hb,rfl⟩⟩
    · simp only [hu,hz',Pi.zero_apply,map_zero,neg_zero,zero_mul,Finset.sum_const_zero,add_zero]
      exact mul_ne_zero (mul_ne_zero (tpow_ne _ _ _) hbn) ha

set_option maxHeartbeats 3800000 in
theorem lower_step (hw : Flip w)
    (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    {g : bigU σ n} (hg : g ∈ congruence σ n (tpow k K l))
    (hc : ∀ i, i ≠ far n → g.val.val i (far n) = 0) :
    t⁻¹*g*t ∈ congruence σ n (tpow k K l) ∧
    ∀ i, i ≠ far n → (t⁻¹*g*t).val.val i (far n) = 0 := by
  have hp : w*g*w⁻¹ ∈ parabolic σ n := by
    apply Subgroup.subset_closure
    intro i hi
    rw [hw.conj_entry,swap_zero]
    exact hc _ fun e => Nat.ne_of_gt hi
      (congrArg Fin.val ((swapEnds n).injective (e.trans (swap_zero n).symm)))
  have hr (j) (hj : j ≠ 0) : g.val.val 0 j = 0 := by
    have h := last_off hp (j := swapEnds n j) (fun e => hj
      ((swapEnds n).injective (e.trans (swap_zero n).symm)))
    rw [hw.conj_entry,swap_far,show swapEnds n (swapEnds n j) = j from Equiv.swap_apply_self _ _ _] at h
    exact h
  let d := torus n (tpow k K 1)⁻¹
  have he (i j) : (t⁻¹*g*t).val.val i j = (d i)⁻¹ * g.val.val i j * d j := by
    change ((t⁻¹).val.val*g.val.val*t.val.val) i j = _
    rw [diagonal_inverse ht,ht,mul_diagonal,diagonal_mul]
  have hm (a : Fin n) : d (mid n a) = 1 := by simp [d,torus,mid,a.isLt.ne]
  have h₀ : d 0 = tpow k K 1 := by simp [d,torus]
  have h₁ : d (far n) = (tpow k K 1)⁻¹ := by simp [d,torus,far]
  have H : Near (tpow k K l) (t⁻¹*g*t) := by
    intro i j
    by_cases h : i = j
    · subst j
      have hn : d i ≠ 0 := by
        rcases cases3 i with rfl | rfl | ⟨i,rfl⟩ <;> simp [hm,h₀,h₁,tpow_ne]
      rw [Matrix.sub_apply,he,mul_comm _ (g.val.val i i),mul_assoc,inv_mul_cancel₀ hn,mul_one,
        Matrix.one_apply_eq]
      exact hg.2.diag i
    rw [Matrix.sub_apply,Matrix.one_apply_ne h,sub_zero,he]
    by_cases h0 : i = 0
    · subst i
      rw [hr j (Ne.symm h),mul_zero,zero_mul]
      exact Deep.zero _
    by_cases hf : j = far n
    · subst j
      rw [hc i h,mul_zero,zero_mul]
      exact Deep.zero _
    apply Deep.mul
    · apply Deep.mul' (hg.2.off h)
      rcases cases3 i with rfl | rfl | ⟨i,rfl⟩
      · contradiction
      · rw [h₁,inv_inv]; exact tpow_mem _ _ _
      · rw [hm,inv_one];exact Subring.one_mem _
    · rcases cases3 j with rfl | rfl | ⟨j,rfl⟩
      · rw [h₀]; exact tpow_mem _ _ _
      · contradiction
      · rw [hm];exact Subring.one_mem _
  exact ⟨⟨near_compact (tpow_mem _ _ _) H,H⟩,fun i hi => by rw [he,hc _ hi,mul_zero,zero_mul]⟩
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
set_option maxHeartbeats 3800000 in
theorem linear_separate {W : Type} [AddCommGroup W] [Module ℂ W] {x y : W}
    (h : ∀ φ : W →ₗ[ℂ] ℂ, φ x = φ y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  rw [map_sub, h, sub_self]

section Ball

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 3800000 in
def depthBall (D : Subgroup G) (e : G ≃* G) (m : ℕ) : Subgroup G where
  carrier := {x | e^[m] x ∈ D}
  one_mem' := by
    change e^[m] 1 ∈ D
    induction m with
    | zero => exact D.one_mem
    | succ m ih => rw [Function.iterate_succ_apply, map_one]; exact ih
  mul_mem' := by
    have he (x y : G) : e^[m] (x*y) = e^[m] x * e^[m] y := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, map_mul]
    intro x y hx hy
    change e^[m] (x*y) ∈ D
    rw [he]
    exact D.mul_mem hx hy
  inv_mem' := by
    have he (x : G) : e^[m] x⁻¹ = (e^[m] x)⁻¹ := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, map_inv]
    intro x hx
    change e^[m] x⁻¹ ∈ D
    rw [he]
    exact D.inv_mem hx

set_option maxHeartbeats 3800000 in
theorem ball_classes (D : Subgroup G) (e : G ≃* G)
    (he : D.map e.toMonoidHom ≤ D) {d : ℕ}
    (hi : (D.map e.toMonoidHom).relIndex D = d) (hd : 0 < d) (m : ℕ) :
    ∃ t : Finset (G ⧸ D), t.Nonempty ∧ ∀ x : G, (x : G ⧸ D) ∈ t ↔ x ∈ depthBall D e m := by
  classical
  let J := depthBall D e m
  have hD : D ≤ J := by
    intro x hx
    change e^[m] x ∈ D
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact he (Subgroup.mem_map_of_mem _ ih)
  obtain ⟨s,hs⟩ := contraction_exceptions D e he hi hd m
  let t := s.filter (fun i => Quotient.out i ∈ J)
  have ht (x : G) : (x : G ⧸ D) ∈ t ↔ x ∈ J := by
    have h : x⁻¹ * Quotient.out (x : G ⧸ D) ∈ J :=
      hD (QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm)
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,h'⟩
      have hh := J.mul_mem h (J.inv_mem h')
      rwa [mul_inv_cancel_right, J.inv_mem_iff] at hh
    · intro hx
      exact ⟨hs x hx, by simpa only [mul_inv_cancel_left] using J.mul_mem hx h⟩
  exact ⟨t, ⟨_, (ht 1).mpr J.one_mem⟩, ht⟩

omit [Module ℂ V] in
open scoped Classical in
set_option maxHeartbeats 3800000 in
theorem ball_sum {D J : Subgroup G} {t : Finset (G ⧸ D)}
    (ht : ∀ x : G, (x : G ⧸ D) ∈ t ↔ x ∈ J)
    (F : G → V) (hF : ∀ x y : G, x⁻¹*y ∈ D → F x = F y)
    (hZ : ∀ x ∉ J, F x = 0) (x : G) :
    (∑ i ∈ t, F (x * Quotient.out i)) =
      if x ∈ J then ∑ i ∈ t, F (Quotient.out i) else 0 := by
  classical
  have ho (i : G ⧸ D) : Quotient.out i ∈ J ↔ i ∈ t := by
    rw [← ht, QuotientGroup.out_eq']
  split
  next hx =>
    let E : (G ⧸ D) ≃ (G ⧸ D) := MulAction.toPerm x
    have hE (i : G ⧸ D) : (↑(x * Quotient.out i) : G ⧸ D) = E i := by
      change x • ((Quotient.out i : G) : G ⧸ D) = x • i
      rw [QuotientGroup.out_eq']
    have hm (i : G ⧸ D) : E i ∈ t ↔ i ∈ t := by
      rw [← hE, ht, J.mul_mem_cancel_left hx, ho]
    refine Finset.sum_bij' (fun i _ => E i) (fun i _ => E.symm i)
      (fun i hi => (hm i).mpr hi)
      (fun i hi => (hm _).mp (by rw [E.apply_symm_apply]; exact hi))
      (fun i _ => E.symm_apply_apply i) (fun i _ => E.apply_symm_apply i) ?_
    intro i _
    apply hF
    rw [← QuotientGroup.eq, hE, QuotientGroup.out_eq']
  next hx =>
    apply Finset.sum_eq_zero
    intro i hi
    apply hZ
    rwa [J.mul_mem_cancel_right ((ho i).mpr hi)]

end Ball

section BallScale

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 3800000 in
theorem ball_scale {D J : Subgroup G} {t : Finset (G ⧸ D)}
    (ht : ∀ x : G, (x : G ⧸ D) ∈ t ↔ x ∈ J)
    (F B : G → V) (hF : ∀ x y : G, x⁻¹*y ∈ D → F x = F y)
    (hB : ∀ x y : G, x⁻¹*y ∈ D → B x = B y)
    (hZ : ∀ x ∉ J, F x = 0) (hY : ∀ x ∉ J, B x = 0)
    {d : ℕ} (e : G ≃* G) (E : (G ⧸ D) ≃ (G ⧸ D) × Fin d)
    (hE : ∀ x : G, (E x).1 = (e x : G ⧸ D))
    (c : ℂ) (hc : ∀ x, B (e x) = c • F x) (x : G) :
    (d : ℂ) • (∑ i ∈ t, B (x * Quotient.out i)) =
      c • (∑ i ∈ t, F (x * Quotient.out i)) := by
  classical
  rw [ball_sum ht B hB hY, ball_sum ht F hF hZ]
  split
  · apply linear_separate
    intro φ
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_sum, map_sum]
    let A := fun i : G ⧸ D => φ (B (Quotient.out i))
    have ho (i : G ⧸ D) : Quotient.out i ∈ J ↔ i ∈ t := by rw [← ht, QuotientGroup.out_eq']
    have hs : HasSum A (∑ i ∈ t, φ (B (Quotient.out i))) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by unfold A; rw [hY _ (mt (ho i).mp hi), map_zero])
    have hs' : HasSum (fun i : G ⧸ D => φ (F (Quotient.out i)))
        (∑ i ∈ t, φ (F (Quotient.out i))) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by rw [hZ _ (mt (ho i).mp hi), map_zero])
    have he := HigherRank.repeated_sum E (fun _ => rfl) hs.summable
    rw [hs.tsum_eq] at he
    apply he.unique
    convert hs'.mul_left c using 1
    funext i
    unfold A
    have hb : B (Quotient.out (E i).1) = B (e (Quotient.out i)) := by
      apply hB
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← hE, QuotientGroup.out_eq']
    rw [hb, hc, map_smul, smul_eq_mul]
  · simp

end BallScale

set_option maxHeartbeats 3800000 in
theorem finite_shuffle {ι A : Type} [AddCommMonoid A] (S : Finset ι) (f g : ι → A)
    (r : ι → ι → Prop) (ex : ∀ i ∈ S, ∃ j ∈ S, r i j)
    (inj : ∀ i j a, r i a → r j a → i = j)
    (he : ∀ i j, r i j → f i = g j) : ∑ i ∈ S, f i = ∑ i ∈ S, g i := by
  classical
  have H (i : S) : ∃ j : S, r i j := by
    obtain ⟨j,hj,hr⟩ := ex i i.property
    exact ⟨⟨j,hj⟩,hr⟩
  choose p hp using H
  have hi : Function.Injective p := by
    intro i j h
    exact Subtype.ext (inj _ _ _ (hp i) (by rw [h]; exact hp j))
  let E := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
  rw [← Finset.sum_attach,← Finset.sum_attach S g]
  exact Finset.sum_equiv E (fun _ => by simp) (fun i _ => he _ _ (hp i))

open HigherRank (OpenAt Smooth SmoothRep Admissible CompactCoefficients factor parameter)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w t : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V} {l : ℕ} {e : unip σ n ≃* unip σ n}

set_option maxHeartbeats 3800000 in
theorem lower_power (hw : Flip w)
    (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    {g : bigU σ n} (hg : g ∈ congruence σ n (tpow k K l))
    (hc : ∀ i, i ≠ far n → g.val.val i (far n) = 0) (r : ℕ) :
    (t^r)⁻¹*g*t^r ∈ congruence σ n (tpow k K l) := by
  induction r generalizing g with
  | zero => simpa using hg
  | succ r ih =>
    obtain ⟨ha,hb⟩ := lower_step hw ht hg hc
    rw [show (t^(r+1))⁻¹*g*t^(r+1) = (t^r)⁻¹*(t⁻¹*g*t)*t^r by rw [pow_succ']; group]
    exact ih ha hb

set_option maxHeartbeats 3800000 in
theorem moved_cell (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) (hl : 2 ≤ l) (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    (het : ∀ u, (e u).val = t*u.val*t⁻¹) (r : ℕ)
    (b : bigU σ n) (hb : b ∈ congruence σ n (tpow k K l))
    (u : unip σ n) (hu : u ∈ depthBall (rootLevel σ n l) e r) :
    ∃ v ∈ depthBall (rootLevel σ n l) e r,
      (t^r*v.val)⁻¹ * (b*(t^r*u.val)) ∈ congruence σ n (tpow k K l) := by
  have hp (x : unip σ n) : (e^[r] x).val = t^r*x.val*(t^r)⁻¹ := by
    clear hu
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply',het,ih,pow_succ'];group
  have hu' : (e^[r] u).val ∈ congruence σ n (tpow k K l) := hu
  obtain ⟨y,hy,m,hm,hmc,h⟩ := split_near hdeg hσ hl ((congruence _ _ _).mul_mem hb hu')
  obtain ⟨v,hv⟩ := e.surjective.iterate r y
  refine ⟨v,show e^[r] v ∈ rootLevel σ n l by rw [hv];exact hy,?_⟩
  rw [← hv,hp,hp] at h
  rw [show b*(t^r*u.val) = t^r*v.val*((t^r)⁻¹*m*t^r) by
    calc
      _ = b*(t^r*u.val*(t^r)⁻¹)*t^r := by group
      _ = _ := by rw [h];group,inv_mul_cancel_left]
  exact lower_power hw ht hm hmc _

set_option maxHeartbeats 3800000 in
noncomputable def ballTranslate (t : bigU σ n) (r : ℕ) (S : Finset (Cells σ n l))
    (F : bigU σ n → V) := ∑ i ∈ S, fun g => F (g * (t^r*i.out.val))

set_option maxHeartbeats 3800000 in
theorem ball_fixed (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) (hl : 2 ≤ l) (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    (het : ∀ u, (e u).val = t*u.val*t⁻¹) (r : ℕ)
    (S : Finset (Cells σ n l))
    (hS : ∀ u : unip σ n, (u : Cells σ n l) ∈ S ↔ u ∈ depthBall (rootLevel σ n l) e r)
    (hF : FixedAt σ F l) : FixedAt σ (ballTranslate t r S F) l := by
  intro g b hb
  let L := congruence σ n (tpow k K l)
  let X := fun i : Cells σ n l => t^r*i.out.val
  simp only [ballTranslate,Finset.sum_apply]
  apply finite_shuffle _ _ _ (fun i j => (X j)⁻¹*(b*X i) ∈ L)
  · intro i hi
    have h : i.out ∈ depthBall (rootLevel σ n l) e r := by
      rw [← hS,QuotientGroup.out_eq'];exact hi
    obtain ⟨v,hv,h⟩ := moved_cell hdeg hσ hw hl ht het r b hb _ h
    let j : Cells σ n l := v
    refine ⟨j,(hS v).mpr hv,?_⟩
    have hh : j.out.val⁻¹*v.val ∈ L :=
      show j.out⁻¹ * v ∈ rootLevel σ n l from
        QuotientGroup.eq.mp (show (j.out : Cells σ n l) = v from QuotientGroup.out_eq' j)
    have hj := L.mul_mem hh h
    unfold X
    rw [show (t^r*j.out.val)⁻¹*(b*(t^r*i.out.val)) = (j.out.val⁻¹*v.val)*((t^r*v.val)⁻¹*(b*(t^r*i.out.val))) by group]
    exact hj
  · intro i j a hi hj
    have hm := L.mul_mem (L.inv_mem hi) hj
    rw [show ((X a)⁻¹*(b*X i))⁻¹*((X a)⁻¹*(b*X j)) = i.out.val⁻¹*j.out.val
      by unfold X;group] at hm
    have he := QuotientGroup.eq.mpr (show i.out⁻¹*j.out ∈ rootLevel σ n l from hm)
    rwa [QuotientGroup.out_eq',QuotientGroup.out_eq'] at he
  · intro i j hj
    have he := hF (g*X j) _ hj
    rw [show g*X j*((X j)⁻¹*(b*X i)) = g*b*X i by group] at he
    exact he

set_option maxHeartbeats 3800000 in
theorem ball_induced (t : bigU σ n) (r : ℕ) (S : Finset (Cells σ n l))
    (hF : Induced τ χ s F) : Induced τ χ s (ballTranslate t r S F) := by
  intro m a h hm u hu g
  simp only [ballTranslate,Finset.sum_apply,mul_assoc (m*u) g,hF m a h hm u hu,map_sum,
    Finset.smul_sum]
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (OpenAt Smooth SmoothRep Admissible CompactCoefficients factor parameter)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w t : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V} {l : ℕ} {e : unip σ n ≃* unip σ n}

set_option maxHeartbeats 3800000 in
theorem compact_level_fix (hF : Induced τ χ s F) (hL : FixedAt σ F l)
    {g : bigU σ n} (hg : g ∈ bigK σ n) (u : smallGroup σ n) (hu : HigherRank.AtLevel k l u) :
    τ u (F g) = F g := by
  obtain ⟨z,hz,hz',_⟩ := pad_open hu
  have hv := hF.levi hz' g
  have hcon : g⁻¹*z*g ∈ congruence σ n (tpow k K l) :=
    ⟨(bigK _ _).mul_mem ((bigK _ _).mul_mem ((bigK _ _).inv_mem hg) hz.1) hg,
      by simpa only [inv_inv] using hz.2.conjugate ((bigK _ _).inv_mem hg)⟩
  rw [show z*g = g*(g⁻¹*z*g) by group,hL _ _ hcon,
    show inducing χ k n s 1 = 1 by simp [inducing,absK],one_smul] at hv
  exact hv.symm

set_option maxHeartbeats 3800000 in
theorem compact_detector
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (inv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (hl : 2 ≤ l) :
    ∃ T : Finset (V →ₗ[ℂ] ℂ), (∀ φ ∈ T, Smooth (OpenAt k (smallGroup σ n)) τ φ) ∧
    ∀ {s χ F}, Induced τ χ s F → FixedAt σ F l → ∀ g ∈ bigK σ n,
    (∀ φ ∈ T, φ (F g) = 0) → F g = 0 := by
  let A := {h : smallGroup σ n | h ∈ smallCompact σ n ∧ HigherRank.AtLevel k l h}
  let L := Subgroup.closure A
  have hl' : OpenAt k (smallGroup σ n) L :=
    ⟨(Subgroup.closure_le _).mpr (fun _ h => h.1),l,by omega,
      fun x hx ha => Subgroup.subset_closure (show x ∈ A from ⟨hx,ha⟩)⟩
  let W : Submodule ℂ V := ⨅ h : L, LinearMap.ker ((τ h.1).toLinearMap - LinearMap.id)
  let : Module.Finite ℂ W := adm L hl'
  obtain ⟨T,hT,ht⟩ := HigherRank.finite_tests H pos inv sm W
  refine ⟨T,hT,?_⟩
  intro s χ F hF hL g hg hv
  refine ht _ ?_ 0 W.zero_mem (fun φ hφ => by rw [hv _ hφ,map_zero])
  refine (Submodule.mem_iInf _).mpr fun t => LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
  change τ t.val (F g) = F g
  have h : t.val ∈ Subgroup.closure A := t.property
  generalize t.val = z at h ⊢
  induction h using Subgroup.closure_induction with
  | mem u hu => exact compact_level_fix hF hL hg _ hu.2
  | one => rw [map_one];rfl
  | mul a b _ _ ha hb => rw [← HigherRank.rep_mul,hb,ha]
  | inv a _ ha =>
    apply (τ a).injective
    rw [HigherRank.rep_mul,mul_inv_cancel,ha,map_one]
    rfl

set_option maxHeartbeats 3800000 in
theorem smooth_pullback (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    {φ : V →ₗ[ℂ] ℂ} (hφ : Smooth (OpenAt k (smallGroup σ n)) τ φ) (z : smallGroup σ n) :
    Smooth (OpenAt k (smallGroup σ n)) τ (φ.comp (τ z).toLinearMap) := by
  obtain ⟨L,hL,hφ⟩ := hφ
  obtain ⟨D,hD,hd⟩ := conjugate_open hdeg hσ z⁻¹ hL
  refine ⟨D,hD,fun u hu v => ?_⟩
  have h := hφ _ (hd u hu) (τ z v)
  rw [inv_inv,HigherRank.rep_mul,inv_mul_cancel_right,← HigherRank.rep_mul] at h
  exact h

set_option maxHeartbeats 3800000 in
theorem open_detector
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (inv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (hl : 2 ≤ l) :
    ∃ T : Finset (V →ₗ[ℂ] ℂ), (∀ φ ∈ T, Smooth (OpenAt k (smallGroup σ n)) τ φ) ∧
    ∀ {s χ F}, Induced τ χ s F → FixedAt σ F l →
      (∀ φ ∈ T, ∀ u : unip σ n, φ (F (w*u.val)) = 0) → F = 0 := by
  classical
  let L := congruence σ n (tpow k K l)
  let C := bigK σ n
  let D := L.subgroupOf C
  let I := C ⧸ D
  have fi : D.FiniteIndex :=
    HigherRank.open_index (k := k) (A := bigU σ n) L (open_level (by omega))
  let : Finite I := Subgroup.finiteIndex_iff_finite_quotient.mp fi
  let : Fintype I := Fintype.ofFinite I
  choose b hb p hp u hu using fun i : I => dense_cell ho hdeg hσ hw hl i.out.val
  choose m a z hm v hv he using fun i => split_parabolic (aut_involutive hdeg σ) (hp i)
  obtain ⟨T,hT,hh⟩ := compact_detector H pos inv sm adm hl
  let A := fun i : I => T.image (fun φ => φ.comp (τ (z i)).toLinearMap)
  refine ⟨Finset.univ.biUnion A,?_,?_⟩
  · intro φ hφ
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hφ
    obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp h
    exact smooth_pullback hdeg hσ (hT _ hψ) _
  intro s χ F hF hL hvan
  have hai (i : I) : F i.out.val = 0 := by
    apply hh hF hL _ i.out.property
    intro φ hφ
    have test := hvan (φ.comp (τ (z i)).toLinearMap)
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hφ⟩) (u i)
    change φ (τ (z i) (F (w*(u i).val))) = 0 at test
    rw [← hL _ _ (hb i),hu,he,hF _ _ _ (hm i) _ (hv i),map_smul,test,smul_zero]
  have hc (g) (hg : g ∈ bigK σ n) : F g = 0 := by
    let y : C := ⟨g,hg⟩
    let i : I := y
    have hy : i.out.val⁻¹*g ∈ L :=
      show i.out⁻¹ * y ∈ D from QuotientGroup.eq.mp (show (i.out : C ⧸ D) = y from QuotientGroup.out_eq' i)
    have h := hL i.out.val _ hy
    rw [mul_inv_cancel_left,hai] at h
    exact h
  funext x
  obtain ⟨m,a,h,hm,v,hv,g,hg,rfl⟩ := iwasawa_levi hdeg hσ x
  rw [hF _ _ _ hm _ hv,hc _ hg,map_zero,smul_zero]
  rfl

set_option maxHeartbeats 3800000 in
theorem chart_support (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w) (hl : 2 ≤ l) (he : Dilates e)
    (φ : V →ₗ[ℂ] ℂ) (hφ : Smooth (OpenAt k (smallGroup σ n)) τ φ) :
    ∃ N : ℕ, ∀ r ≥ N, ∀ {s χ F}, Induced τ χ s F → FixedAt σ F l → F 1 = 0 →
       ∀ u : unip σ n, e^[r] u ∉ rootLevel σ n l → φ (F (w*u.val)) = 0 := by
  obtain ⟨S,hS,hsupp⟩ := support_fixed sm adm cpt φ hφ hl
  obtain ⟨C,hC⟩ := levi_bound hdeg hσ S hS
  let N := (l+2)+(l+2)+C+l
  refine ⟨N,fun r hr s χ F hF hL h0 u hn => ?_⟩
  obtain ⟨p,hp,y,hy,hpy⟩ := iwasawa hdeg hσ (w*u.val)
  obtain ⟨m,a,h,hm,_,hh,b,hb,heq⟩ := split_coordinates (aut_involutive hdeg σ) hp
  by_cases hs : (h : smallGroup σ n ⧸ smallCompact σ n) ∈ S
  · have hn' : e^[N] u ∉ rootLevel σ n l := by
      intro hu
      apply hn
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
      clear hn hr
      induction a with
      | zero => exact hu
      | succ a ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact he.into l (Subgroup.mem_map_of_mem _ ih)
    have hc (i j) : tpow k K C * p.val.val (mid n i) (mid n j) ∈ ints k K := by
      have h' := hC h hs i j
      rw [hh] at h'
      exact h'
    have hg := (outside_chart hdeg hσ hw he l C u hp hpy hy hc).resolve_right hn'
    obtain ⟨t,ht,hpt,_⟩ := lower_chart (aut_involutive hdeg σ) hw hg
    obtain ⟨z,d,hz,hz',q,hq,h⟩ := split_parabolic (aut_involutive hdeg σ) hpt
    have ht' : t ∈ congruence σ n (tpow k K l) :=
      ⟨ht.1,ht.2.weaken (tpow_dvd (show l ≤ l+2 by omega))⟩
    rw [← hL _ _ ht',h,← mul_one (z*q),hF _ _ _ hz' _ hq,h0,map_zero,smul_zero,map_zero]
  · rw [hpy,heq,hF _ _ _ hm _ hb,map_smul,hsupp h hs (F y) (compact_level_fix hF hL hy),
      smul_zero]
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (OpenAt Smooth SmoothRep Admissible CompactCoefficients factor parameter)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w t : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V} {l : ℕ} {e : UnitaryV4.unip σ n ≃* UnitaryV4.unip σ n}

set_option maxHeartbeats 3800000 in
theorem Induced.scale (hF : Induced τ χ s F) (c : ℂ) : Induced τ χ s (c • F) := by
  intro m a h hm u hu g
  simp only [Pi.smul_apply,hF _ _ _ hm _ hu,map_smul]
  rw [smul_comm c]

set_option maxHeartbeats 3800000 in
theorem power_at_w (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hw : Flip w) (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    (hF : Induced τ χ s F) (r : ℕ) (g : bigU σ n) :
    F (w*t^r*g) = (inducing χ k n s (flipUnit σ (firstT k K)))^r • F (w*g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := hw.conj_levi hdeg (dilation_levi ht)
    rw [show w*t^(r+1)*g = (w*t*w⁻¹)*(w*t^r*g) by rw [pow_succ'];group,hF.levi h,
      ih,pow_succ',mul_smul,map_one]
    rfl

set_option maxHeartbeats 3800000 in
theorem ball_at_w (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hw : Flip w) (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    (het : ∀ u, (e u).val = t*u.val*t⁻¹)
    (hF : Induced τ χ s F) (r : ℕ) (S : Finset (Cells σ n l)) (x : unip σ n)
    (φ : V →ₗ[ℂ] ℂ) :
    φ (ballTranslate t r S F (w*x.val)) =
      (inducing χ k n s (flipUnit σ (firstT k K)))^r •
      ∑ i ∈ S, φ (F (w*((e.symm^[r] x)*i.out).val)) := by
  have hp : (e.symm^[r] x).val = (t^r)⁻¹*x.val*t^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      have h := het (e.symm (e.symm^[r] x))
      rw [e.apply_symm_apply,ih] at h
      rw [show (e.symm (e.symm^[r] x)).val = t⁻¹*((t^r)⁻¹*x.val*t^r)*t by rw [h];group,
        pow_succ]
      group
  simp only [ballTranslate,Finset.sum_apply,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show w*x.val*(t^r*i.out.val) = w*t^r*((e.symm^[r] x)*i.out).val by
    rw [Subgroup.coe_mul,hp];group,power_at_w hdeg hw ht hF,map_smul]

set_option maxHeartbeats 3800000 in
theorem dilation_average
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (inv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (hF : Induced τ χ s F) (h₀ : F 1 = 0) (hl : 2 ≤ l) (hL : FixedAt σ F l)
    (ht : t.val.val = diagonal (torus n (tpow k K 1)⁻¹))
    (het : ∀ u, (e u).val = t*u.val*t⁻¹) (he : Dilates e)
    (hT : FixedAt σ (fun x => F (x*t)) l) :
    ∃ r : ℕ, ∃ S : Finset (Cells σ n l), S.Nonempty ∧
      ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ) • ballTranslate t r S (fun x => F (x*t)) =
      inducing χ k n s (flipUnit σ (firstT k K)) • ballTranslate t r S F := by
  classical
  let d := Fintype.card k ^ (2*(n+1))
  let c := inducing χ k n s (flipUnit σ (firstT k K))
  let D := rootLevel σ n l
  have hd : 0 < d := pow_pos Fintype.card_pos _
  have hi := dilation_index ho hdeg hσ hl he
  obtain ⟨T,hT',hdet⟩ := open_detector H pos inv sm adm ho hdeg hσ hw hl
  choose N hN using fun i : T => chart_support sm adm cpt hdeg hσ hw hl he _ (hT' _ i.property)
  let r := Finset.univ.sup N
  obtain ⟨S,hS,hS'⟩ := ball_classes D e (he.into l) hi hd r
  obtain ⟨E,hE⟩ := quotient_contraction D e (he.into l) hi hd
  have hm := dilation_levi ht
  have hB := hF.translate t
  have h₁ : F (1*t) = 0 := by rw [one_mul, ← mul_one t, hF.levi hm, h₀, map_zero, smul_zero]
  refine ⟨r,S,hS,sub_eq_zero.mp (hdet
    (((ball_induced t r S hB).scale (d : ℂ)).diff (ball_induced t r S hF) c) ?_ ?_)⟩
  · intro g u hu
    simp only [Pi.sub_apply, Pi.smul_apply,
      ball_fixed hdeg hσ hw hl ht het r S hS' hT g u hu,
      ball_fixed hdeg hσ hw hl ht het r S hS' hL g u hu]
  intro φ hφ x
  let i : T := ⟨φ,hφ⟩
  have hr : N i ≤ r := Finset.le_sup (f := N) (Finset.mem_univ i)
  have Havg := ball_scale hS' (fun u => φ (F (w*u.val))) (fun u => φ (F (w*u.val*t)))
    (fun u v h => congrArg φ (hL.congr w u v h)) (fun u v h => congrArg φ (hT.congr w u v h))
    (hN i r hr hF hL h₀) (hN i r hr hB hT h₁) e E hE c (fun u => by
      rw [het,show w*(t*u.val*t⁻¹)*t = (w*t*w⁻¹)*(w*u.val) by group,
        hF.levi (hw.conj_levi hdeg hm),map_one, map_smul] <;> rfl) (e.symm^[r] x)
  simp only [Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,sub_eq_zero]
  rw [ball_at_w hdeg hw ht het hB,ball_at_w hdeg hw ht het hF,
      smul_comm (d : ℂ),smul_comm c _ (∑ j ∈ S, φ (F (w*(e.symm^[r] x*j.out).val)))]
  exact congrArg (fun y : ℂ => c^r • y) Havg

set_option maxHeartbeats 3800000 in
theorem kernel_at_one
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (inv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (hd : factor (χ (squareT k K) : ℂ) ∣ Q) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (R : (bigU σ n → V) →ₗ[ℂ] V) (hF : Induced τ χ s F) (hL : LocallyFixed σ F)
    (hB : Induced τ χ s (fun g => R (fun x => F (x*g)))) (h₀ : F 1 = 0) : R F = 0 := by
  obtain ⟨t,e,ht,het,he⟩ := dilation_data (n := n) σ
  obtain ⟨b,hb⟩ := hL.translate hdeg hσ t
  obtain ⟨a,ha⟩ := hL
  let l := a+b+2
  obtain ⟨r,S,hS,havg⟩ := dilation_average H pos inv sm adm cpt ho hdeg hσ hw hF h₀ (l := l)
    (by unfold l;omega) (ha l (by unfold l;omega)) ht het he (hb l (by unfold l;omega))
  let d := ((Fintype.card k ^ (2*(n+1)) : ℕ) : ℂ)
  let c := inducing χ k n s (flipUnit σ (firstT k K))
  let v := inducing χ k n s (firstT k K)
  let A := fun g => R (fun x => F (x*g))
  have hR (r : ℕ) (g) : A (t^r*g) = v^r • A g := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hz : A (t*(t^r*g)) = v • A (t^r*g) := by
        have hx := hB.levi (dilation_levi ht) (t^r*g)
        rw [map_one] at hx
        exact hx
      rw [pow_succ',mul_assoc,hz,ih,pow_succ',mul_smul]
  have h₁ (u : unip σ n) : R (fun x => F (x*(t^r*u.val))) = v^r • R F := by
    change A (t^r*u.val) = _
    rw [hR]
    have hz : A (u.val*1) = A 1 := hB.unip u 1
    simp only [A,mul_one] at hz
    rw [show A u.val = R F from hz]
  have h₂ (u : unip σ n) : R (fun x => F (x*(t^r*u.val)*t)) = v^r • (v • R F) := by
    have hz : A (u.val*t) = A t := hB.unip u t
    have hx : A t = v • R F := by
      have h := hB.levi (dilation_levi ht) 1
      simp only [mul_one,map_one] at h
      exact h
    simp only [mul_assoc]
    change A (t^r*(u.val*t)) = _
    rw [hR,hz,hx]
  have hh := congrArg R havg
  simp only [ballTranslate,map_smul,map_sum,h₁,h₂,Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ] at hh
  change d • ((S.card : ℂ) • (v^r • (v • R F))) = c • ((S.card : ℂ) • (v^r • R F)) at hh
  rw [smul_comm d,smul_comm c,smul_comm d,smul_comm c,← mul_smul d v] at hh
  have hne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  have hz := sub_eq_zero.mpr hh
  rw [← smul_sub,← smul_sub,← sub_smul] at hz
  have hsep : d*v ≠ c := regular_separation hdeg σ n hd hs
  have hv : v^r ≠ 0 := pow_ne_zero _ (inducing_ne _ _ _ _ _)
  exact (smul_eq_zero.mp ((smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hne)).resolve_left hv)
    ).resolve_left (sub_ne_zero.mpr hsep)
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (OpenAt Smooth SmoothRep Admissible CompactCoefficients factor parameter)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w t : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V} {l : ℕ} {e : unip σ n ≃* unip σ n}

variable {M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

set_option maxHeartbeats 3800000 in
theorem scalar_at_point
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (inv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (irr : HigherRank.Simple τ)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (hd : factor (χ (squareT k K) : ℂ) ∣ Q) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (R : (bigU σ n → V) →ₗ[ℂ] V) :
    ∃ c : ℂ, ∀ F : bigU σ n → V, Induced τ χ s F → LocallyFixed σ F →
      Induced τ χ s (fun g => R (fun x => F (x*g))) → R F = c • F 1 := by
  let A : (bigU σ n → V) →ₗ[ℂ] (bigU σ n → V) := {
    toFun := fun f g => R (fun x => f (x*g))
    map_add' := by
      intro f g
      funext u
      exact map_add R (fun x => f (x*u)) (fun x => g (x*u))
    map_smul' := by
      intro c f
      funext u
      exact map_smul R c (fun x => f (x*u)) }
  have one (f) : A f 1 = R f := by change R (fun x => f (x*1)) = _;simp
  have hzero : Induced τ χ s (0 : bigU σ n → V) := by
    intro m a h hm u hu g
    simp
  have hadd {F B : bigU σ n → V} (h : Induced τ χ s F) (h' : Induced τ χ s B) :
      Induced τ χ s (F+B) := by
    simpa only [neg_smul,one_smul,sub_neg_eq_add] using h.diff h' (-1)
  let W : Submodule ℂ (bigU σ n → V) := Submodule.mk
    ⟨⟨{F | Induced τ χ s F ∧ LocallyFixed σ F ∧ Induced τ χ s (A F)},by
      rintro x y ⟨h,hx,h'⟩ ⟨j,hy,j'⟩
      refine ⟨hadd h j,?_,by rw [map_add];exact hadd h' j'⟩
      simpa only [neg_smul,one_smul,sub_neg_eq_add] using hx.diff hy (-1)
    ⟩,⟨hzero,⟨0,fun _ _ _ _ _ => rfl⟩,by rw [map_zero];exact hzero⟩⟩ (by
      rintro c x ⟨h,⟨a,ha⟩,h'⟩
      refine ⟨Induced.scale h c,⟨a,fun i hi g b hb => ?_⟩,by rw [map_smul];exact Induced.scale h' c⟩
      simp only [Pi.smul_apply,ha i hi g b hb])
  let E : W →ₗ[ℂ] V := (LinearMap.proj (1 : bigU σ n)).comp W.subtype
  let D := R.comp W.subtype
  have vanish (x : W) (hx : E x = 0) : D x = 0 :=
    kernel_at_one H pos inv sm adm cpt ho hdeg hσ hw hd hs R
      x.property.1 x.property.2.1 x.property.2.2 hx
  have tr (h : smallGroup σ n) (x : W) : ∃ y : W, E y = τ h (E x) ∧ D y = τ h (D x) := by
    let z := centerMap σ n h
    let y := fun g => x.val (g*z)
    have ha (g) : A y g = A x.val (g*z) := by
      change R (fun a => x.val (a*g*z)) = R (fun a => x.val (a*(g*z)))
      simp only [mul_assoc]
    have hy : y ∈ W := by
      refine ⟨x.property.1.translate z,x.property.2.1.translate hdeg hσ z,?_⟩
      rw [show A y = fun g => A x.val (g*z) by funext g;exact ha g]
      exact x.property.2.2.translate z
    have hv {f : bigU σ n → V} (hf : Induced τ χ s f) : f (1*z) = τ h (f 1) := by
      rw [show 1*z = z*1 by simp,hf.levi (center_levi h),
        show inducing χ k n s 1 = 1 by simp [inducing,absK],one_smul]
    refine ⟨⟨y,hy⟩,hv x.property.1,?_⟩
    change R y = τ h (R x.val)
    rw [← one,ha,hv x.property.2.2,one]
  obtain ⟨c,hc⟩ := HigherRank.scalar_descent sm adm irr E D vanish tr
  exact ⟨c,fun F h h' h'' => hc ⟨F,h,h',h''⟩⟩

set_option maxHeartbeats 3800000 in
theorem regular_scalar
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (pos : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (inv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (irr : HigherRank.Simple τ)
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hQ : Q ≠ 0) (hd : factor (χ (squareT k K) : ℂ) ∣ Q)
    (hd' : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (hM : Operator τ w χ Q M) (hM' : Operator τ w ψ Q M')
    (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (hs' : Q.eval (parameter (Fintype.card k) (-s)) ≠ 0) :
    ∃ z : ℂ, ∀ f, Flat τ χ f → ∀ f', Flat τ ψ f' →
      (∀ v ∈ bigK σ n, f' (-s) v = M f s v) → ∀ g, M' f' (-s) g = z • f s g := by
  have hu : ‖(ψ (squareT k K) : ℂ)‖ = 1 := by rw [hψ, Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  have sep (v y : V) := HigherRank.smooth_separates H pos inv sm (x := v) (y := y)
  obtain ⟨T,hT⟩ := hM.functional ho hdeg hσ hw sm cpt sep hQ (hχ _) hd s hs
  obtain ⟨T',hT'⟩ := hM'.functional ho hdeg hσ hw sm cpt sep hQ hu hd' (-s) hs'
  let R := doubleIntegral w T T'
  obtain ⟨z,hz⟩ := scalar_at_point H pos inv sm adm cpt irr ho hdeg hσ hw hd hs R
  refine ⟨z, ?_⟩
  intro f hf f' hf' he g
  have h₁ := hM.induced hf sep ho hdeg hσ hw hψ hQ s hs
  have h₂ := hM'.induced hf' sep ho hdeg hσ hw (dual_revert hdeg hψ) hQ (-s) hs'
  rw [neg_neg] at h₂
  have he' := (hf'.induced (-s)).eq_of_compact hdeg hσ h₁ he
  have hR (y : bigU σ n) : R (fun x => f s (x*y)) = M' f' (-s) y := by
    rw [← hT' f' hf' y, he']
    change T' (fun u => T (fun v => f s (w*v.val*(w*u.val)*y))) = _
    simp only [mul_assoc (w*_ ) (w*_ ) y, hT f hf]
  have hL := (hf.locallyFixed s).translate hdeg hσ g
  have hB : Induced τ χ s (fun y => R (fun x => f s (x*y*g))) := by
    simp only [mul_assoc, hR]
    exact h₂.translate g
  have h := hz _ ((hf.induced s).translate g) hL hB
  simpa only [one_mul, hR] using h
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (fiber)
section Cosets
variable {G : Type} [Group G]

set_option maxHeartbeats 3800000 in
def BiSection (C : Subgroup G) (S : Set G) : Prop :=
  (∀ x : G, ∃ a ∈ S, a⁻¹*x ∈ C) ∧ (∀ x : G, ∃ a ∈ S, x*a⁻¹ ∈ C) ∧
    ∀ a ∈ S, ∀ b ∈ S, (a⁻¹*b ∈ C ∨ a*b⁻¹ ∈ C) → a = b

abbrev conjugate (C : Subgroup G) (x : G) := C.map (MulAut.conj x).toMonoidHom
abbrev side (C : Subgroup G) (x : G) := C ⧸ (conjugate C x).subgroupOf C

set_option maxHeartbeats 3800000 in
theorem in_conjugate (C : Subgroup G) (x t : G) :
    t ∈ conjugate C x ↔ x⁻¹*t*x ∈ C := by
  constructor
  · rintro ⟨y,hy,he⟩
    change x*y*x⁻¹ = t at he
    rwa [← he,show x⁻¹*(x*y*x⁻¹)*x = y by group]
  · intro h
    refine ⟨_,h,?_⟩
    change x*(x⁻¹*t*x)*x⁻¹ = t
    group

set_option maxHeartbeats 3800000 in
theorem balanced (C : Subgroup G) (x : G)
    (hc : C.Commensurable (conjugate C x))
    (hm : ratio C (conjugate C x) = 1) :
    Nonempty (side C x ≃ side C x⁻¹) := by
  have ha : C.relIndex (conjugate C x) = (conjugate C x).relIndex C := by
    have hn : ((conjugate C x).relIndex C : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hc.2.relIndex_ne_zero
    unfold ratio at hm
    exact_mod_cast (div_eq_one_iff_eq hn).mp hm
  have hb : (conjugate C x⁻¹).relIndex C = C.relIndex (conjugate C x) := by
    have he : (conjugate C x⁻¹).map (MulAut.conj x).toMonoidHom = C := by
      ext a
      change a ∈ conjugate (conjugate C x⁻¹) x ↔ a ∈ C
      rw [in_conjugate,in_conjugate,show (x⁻¹)⁻¹*(x⁻¹*a*x)*x⁻¹ = a by group]
    conv_rhs => lhs;rw [← he]
    exact (Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj x).injective).symm
  have he : Nat.card (side C x) = Nat.card (side C x⁻¹) := (hb.trans ha).symm
  let : Finite (side C x) := Nat.finite_of_card_ne_zero hc.2.relIndex_ne_zero
  let : Finite (side C x⁻¹) := Nat.finite_of_card_ne_zero (he.symm.trans_ne hc.2.relIndex_ne_zero)
  exact ⟨(Finite.equivFinOfCardEq he).trans (Finite.equivFin (side C x⁻¹)).symm⟩

set_option maxHeartbeats 3800000 in
theorem bisect (C : Subgroup G) (E : ∀ x : G, side C x ≃ side C x⁻¹) :
    ∃ S : Set G, BiSection C S := by
  classical
  let I := DoubleCoset.Quotient (C : Set G) C
  let rep (x : G) (a : side C x) := a.out.val*x*((E x a).out.val)⁻¹
  let S := {z | ∃ (q : I) (a : side C q.out), z = rep q.out a}
  have cls (q : I) (a : side C q.out) : DoubleCoset.mk C C (rep q.out a) = q :=
    (DoubleCoset.eq.mpr (show ∃ h ∈ C, ∃ k ∈ C, rep q.out a = h*q.out*k from
      ⟨_,a.out.property,_,C.inv_mem (E q.out a).out.property,rfl⟩)).symm.trans
      (DoubleCoset.out_eq' q)
  have lemma1 (x : G) (a b : C) :
      (a : side C x) = b ↔ x⁻¹*(a.val⁻¹*b.val)*x ∈ C := by
    rw [QuotientGroup.eq]
    exact in_conjugate _ _ _
  have dec (y : G) : ∃ (q : I) (h k : C), y = h.val*q.out*k.val⁻¹ := by
    let q := DoubleCoset.mk C C y
    obtain ⟨h,hh,k,hk,he⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' q)
    exact ⟨q,⟨h,hh⟩,⟨k⁻¹,C.inv_mem hk⟩,by simpa only [inv_inv] using he⟩
  refine ⟨S,?_,?_,?_⟩
  · intro y
    obtain ⟨q,h,k,rfl⟩ := dec y
    let x := q.out
    let a : side C x := h
    refine ⟨rep x a,⟨q,a,rfl⟩,?_⟩
    have hh := (lemma1 x a.out h).mp (QuotientGroup.out_eq' a)
    have hv := C.mul_mem (C.mul_mem (E x a).out.property hh) (C.inv_mem k.property)
    change (a.out.val*x*(E x a).out.val⁻¹)⁻¹*(h.val*x*k.val⁻¹) ∈ C
    rw [show (a.out.val*x*(E x a).out.val⁻¹)⁻¹*(h.val*x*k.val⁻¹) =
      (E x a).out.val*(x⁻¹*(a.out.val⁻¹*h.val)*x)*k.val⁻¹ by group]
    exact hv
  · intro y
    obtain ⟨q,h,k,rfl⟩ := dec y
    let x := q.out
    let a := (E x).symm (k : side C x⁻¹)
    refine ⟨rep x a,⟨q,a,rfl⟩,?_⟩
    have hk := (lemma1 x⁻¹ k (E x a).out).mp
      (by rw [QuotientGroup.out_eq',show E x a = _ from (E x).apply_symm_apply _])
    rw [inv_inv] at hk
    change h.val*x*k.val⁻¹*(a.out.val*x*(E x a).out.val⁻¹)⁻¹ ∈ C
    rw [show h.val*x*k.val⁻¹*(a.out.val*x*(E x a).out.val⁻¹)⁻¹ =
      h.val*(x*(k.val⁻¹*(E x a).out.val)*x⁻¹)*a.out.val⁻¹ by group]
    exact C.mul_mem (C.mul_mem h.property hk) (C.inv_mem a.out.property)
  · rintro _ ⟨q,a,rfl⟩ _ ⟨q',b,rfl⟩ h
    have eq : q = q' := by
      refine (cls q a).symm.trans (Eq.trans (DoubleCoset.eq.mpr ?_) (cls q' b))
      rcases h with h|h
      · exact ⟨1,C.one_mem,_,h,by group⟩
      · exact ⟨_,C.inv_mem h,1,C.one_mem,by group⟩
    subst q'
    apply congrArg (rep q.out)
    let x := q.out
    rcases h with h|h
    · have hh := C.mul_mem (C.mul_mem (C.inv_mem (E x a).out.property) h) (E x b).out.property
      have hi : x⁻¹*(a.out.val⁻¹*b.out.val)*x ∈ C := by
        rw [show x⁻¹*(a.out.val⁻¹*b.out.val)*x =
          (E x a).out.val⁻¹*(rep x a)⁻¹*rep x b*(E x b).out.val by unfold rep;group,
          mul_assoc (E x a).out.val⁻¹ _ (rep x b)]
        exact hh
      simpa only [QuotientGroup.out_eq'] using (lemma1 x a.out b.out).mpr hi
    · have hh := C.mul_mem (C.mul_mem (C.inv_mem a.out.property) h) b.out.property
      apply (E x).injective
      have hi : (x⁻¹)⁻¹*((E x a).out.val⁻¹*(E x b).out.val)*x⁻¹ ∈ C := by
        rw [show (x⁻¹)⁻¹*((E x a).out.val⁻¹*(E x b).out.val)*x⁻¹ =
          a.out.val⁻¹*(rep x a*(rep x b)⁻¹)*b.out.val by unfold rep;group]
        exact hh
      simpa only [QuotientGroup.out_eq'] using (lemma1 x⁻¹ _ _).mpr hi

end Cosets
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (OpenAt Smooth SmoothRep Admissible CompactCoefficients factor parameter)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w t : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V} {l : ℕ} {e : unip σ n ≃* unip σ n}

open HigherRank (fiber)
set_option maxHeartbeats 3800000 in
def blockLevi (w : bigU σ n) : Subgroup (bigU σ n) :=
  parabolic σ n ⊓ (parabolic σ n).comap (MulAut.conj w).toMonoidHom

set_option maxHeartbeats 3800000 in
theorem Levi.block {a : Kˣ} {h : smallGroup σ n} {m : bigU σ n}
    (hm : Levi m a h) (hw : Flip w) : m ∈ blockLevi w := ⟨levi_in_P hm,hw.switch hm⟩

set_option maxHeartbeats 3800000 in
theorem block_shape (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hw : Flip w) {m : bigU σ n} (hm : m ∈ blockLevi w) :
    ∃ a h, Levi m a h := by
  obtain ⟨_,a,h,_,ha,hh,_⟩ := split_coordinates (aut_involutive hdeg σ) hm.1
  have hu : w*m*w⁻¹ ∈ parabolic σ n := hm.2
  refine ⟨a,h,ha.symm,?_,fun i j => congrFun (congrFun hh.symm i) j,?_⟩
  · change m.val.val (far n) (far n) = _
    rw [ha];exact eq_inv_of_mul_eq_one_right (corners hm.1)
  intro i j hij
  rcases hij with h|h|h|h
  · have hi : i = 0 := Fin.ext h.1
    subst i
    have hx := last_off hu (j := swapEnds n j) fun e =>
      h.2 (congrArg Fin.val ((swapEnds n).injective (e.trans (swap_zero n).symm)))
    rw [hw.conj_entry,swap_far,show swapEnds n (swapEnds n j) = j from Equiv.swap_apply_self _ _ _] at hx
    exact hx
  · rw [show j = 0 from Fin.ext h.2]
    exact parabolic_col hm.1 i (Nat.pos_of_ne_zero h.1)
  · rw [show i = far n from Fin.ext h.1]
    exact last_off hm.1 (fun e => h.2 (congrArg Fin.val e))
  · rw [show j = far n from Fin.ext h.2]
    have hx := parabolic_col hu (swapEnds n i) (Nat.pos_of_ne_zero fun e =>
      h.1 (congrArg Fin.val ((swapEnds n).injective ((show swapEnds n i = 0 from Fin.ext e).trans
        (swap_far n).symm))))
    rw [hw.conj_entry,swap_zero,show swapEnds n (swapEnds n i) = i from Equiv.swap_apply_self _ _ _] at hx
    exact hx

set_option maxHeartbeats 3800000 in
theorem block_inv (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hw : Flip w) {g : bigU σ n} {a : Kˣ} {h : smallGroup σ n} (hg : Levi g a h) :
    Levi g⁻¹ a⁻¹ h⁻¹ := by
  let p : parabolic σ n := ⟨g,levi_in_P hg⟩
  obtain ⟨b,u,hu⟩ := block_shape hdeg hw ((blockLevi w).inv_mem (hg.block hw))
  have e : firstProj σ n p = a := Units.ext hg.1
  have d : midProj σ n p = h := by
    apply Subtype.ext
    apply Units.ext
    rw [midProj_val]
    exact Matrix.ext hg.2.2.1
  have e' : firstProj σ n (p⁻¹) = b := Units.ext hu.1
  have d' : midProj σ n (p⁻¹) = u := by
    apply Subtype.ext
    apply Units.ext
    rw [midProj_val]
    exact Matrix.ext hu.2.2.1
  rw [map_inv,e] at e'
  rw [map_inv,d] at d'
  rwa [e',d']

set_option maxHeartbeats 3800000 in
theorem block_compact (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hw : Flip w) {m : bigU σ n} (hm : m ∈ blockLevi w)
    {u : bigU σ n} (hu : u ∈ unip σ n) (h : m*u ∈ bigK σ n) : m ∈ bigK σ n := by
  obtain ⟨a,z,hz⟩ := block_shape hdeg hw hm
  have eq (i j) : (m*u).val.val i j = m.val.val i j ∨ m.val.val i j = 0 := by
    rcases cases3 i with rfl|rfl|⟨i,rfl⟩ <;> rcases cases3 j with rfl|rfl|⟨j,rfl⟩
    · left
      rw [mul_first _ _ (parabolic_col (radical_shape hu).1),(radical_shape hu).2.1,mul_one]
    all_goals try { right; apply hz.2.2.2; simp [far,mid] <;> omega }
    · left
      change (m.val.val*u.val.val) _ _ = _
      rw [Matrix.mul_apply,Finset.sum_eq_single (far n)]
      · rw [show u.val.val (far n) (far n) = 1 from radical_diag ⟨u,hu⟩ _,mul_one]
      · intro j _ hj; rw [last_off hm.1 hj,zero_mul]
      · simp
    · left
      change innerBlock (m*u).val.val i j = _
      rw [parabolic_block_mul hm.1 (radical_shape hu).1,(radical_shape hu).2.2,Matrix.mul_one]
      rfl
  apply mem_compact
  intro i j
  rcases eq i j with e|e
  · rw [← e];exact integral_entries h i j
  · rw [e];exact Subring.zero_mem _

set_option maxHeartbeats 3800000 in
theorem Levi.central_diag {a b : Kˣ} {z : smallGroup σ n} {x y : bigU σ n}
    (hx : x.val.val = Matrix.diagonal (ends σ n a)) (hy : Levi y b z) : x*y = y*x := by
  apply Subtype.ext
  apply Units.ext
  change x.val.val * y.val.val = y.val.val * x.val.val
  rw [hx]
  ext i j
  rw [diagonal_mul,mul_diagonal,mul_comm]
  by_cases eq : ends σ n a i = ends σ n a j
  · rw [eq]
  have h : y.val.val i j = 0 := by
    apply hy.2.2.2
    unfold ends at eq
    split_ifs at eq <;> first | contradiction | omega
  rw [h,zero_mul,zero_mul]

set_option maxHeartbeats 3800000 in
theorem block_modulus (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) {m : bigU σ n} (hm : m ∈ blockLevi w) :
    modulus (bigK σ n) (blockLevi w) m = 1 := by
  let C := bigK σ n
  let D := blockLevi w
  have hc := compact_commensurable (n := n) hdeg hσ
  have hc' (h : smallGroup σ n) : modulus C D (centerMap σ n h) = 1 := by
    apply small_char hdeg hσ n (fun z => modulus C D (centerMap σ n z)) _ h
    refine ⟨fun y z => ?_,fun y => modulus_re_pos _ _ hc _,fun y hy => ?_⟩
    · dsimp only
      rw [map_mul,modulus_mul _ _ hc (Subgroup.le_normalizer ((center_levi y).block hw))]
    · exact modulus_compact _ (center_compact (small_mem hy))
  obtain ⟨a,z,hz⟩ := block_shape hdeg hw hm
  let d := m*(centerMap σ n z)⁻¹
  have he : fiber D C d = C.comap D.subtype := by
    ext y
    rw [fiber_iff,Subgroup.mem_comap]
    obtain ⟨b,u,hu⟩ := block_shape hdeg hw y.property
    have hdy : d*y.val = y.val*d := Levi.central_diag hz.diagonal hu
    rw [mul_assoc,← hdy,inv_mul_cancel_left] <;> rfl
  have hv : modulus C D d = 1 := by rw [modulus,he,ratio_self]
  have hd : d ∈ D := D.mul_mem hm (D.inv_mem ((center_levi z).block hw))
  change modulus C D m = 1
  rw [show m = d*centerMap σ n z by unfold d;group,modulus_mul _ _ hc (Subgroup.le_normalizer hd),
    hv,hc',mul_one]

set_option maxHeartbeats 3800000 in
theorem block_reps (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) :
    ∃ S : Set (blockLevi w), BiSection ((bigK σ n).comap (blockLevi w).subtype) S := by
  let D := blockLevi w
  let C := (bigK σ n).comap D.subtype
  have h (x : D) : Nonempty (side C x ≃ side C x⁻¹) := by
    have he : conjugate C x = fiber D (bigK σ n) x.val := by
      ext y
      rw [in_conjugate,fiber_iff]
      rfl
    apply balanced
    · rw [he]
      exact (compact_commensurable hdeg hσ x.val).comap D.subtype
    · rw [he]; exact block_modulus hdeg hσ hw x.property
  exact bisect C (fun x => (h x).some)

noncomputable abbrev rootCompact (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) :=
  (bigK σ n).comap (unip σ n).subtype

/- A double decomposition relating the two unipotent integrands. -/
set_option maxHeartbeats 3800000 in
def HasRow (w : bigU σ n) (u : unip σ n) (m : blockLevi w) (b : unip σ n) : Prop :=
  ∃ y ∈ bigK σ n, w*u.val = m.val*b.val*y

set_option maxHeartbeats 3800000 in
theorem reverse_row (hw : Flip w) {u b : unip σ n} {m : blockLevi w}
    (hh : HasRow w u m b) {m' : blockLevi w} (hm' : m'.val = w*m.val⁻¹*w⁻¹) : HasRow w b m' u := by
  obtain ⟨y,hy,he⟩ := hh
  refine ⟨y⁻¹,(bigK σ n).inv_mem hy,?_⟩
  rw [hm',hw.inv]
  calc
    _ = w*m.val⁻¹*(m.val*b.val*y)*y⁻¹ := by group
    _ = _ := by rw [← he];group

set_option maxHeartbeats 3800000 in
theorem switch_block (hw : Flip w) (x : blockLevi w) : w*x.val⁻¹*w⁻¹ ∈ blockLevi w := by
  have h := (blockLevi w).inv_mem x.property
  refine ⟨h.2,?_⟩
  change w*(w*x.val⁻¹*w⁻¹)*w⁻¹ ∈ parabolic σ n
  have hww : w*w = 1 := by simpa only [hw.inv] using inv_mul_cancel w
  rw [hw.inv,show w*(w*x.val⁻¹*w)*w = (w*w)*x.val⁻¹*(w*w) by group,hww,one_mul,mul_one]
  exact h.1

set_option maxHeartbeats 3800000 in
def revBlock (hw : Flip w) (x : blockLevi w) : blockLevi w :=
  ⟨_,switch_block hw x⟩

set_option maxHeartbeats 3800000 in
theorem rev_invol (hw : Flip w) : Function.Involutive (revBlock hw) := by
  intro x
  apply Subtype.ext
  change w*(w*x.val⁻¹*w⁻¹)⁻¹*w⁻¹ = x.val
  have hww : w*w = 1 := by simpa only [hw.inv] using inv_mul_cancel w
  rw [show w*(w*x.val⁻¹*w⁻¹)⁻¹*w⁻¹ = (w*w)*x.val*(w*w)⁻¹ by group,hww,one_mul,inv_one,mul_one]

set_option maxHeartbeats 3800000 in
theorem switch_in_K (hw : Flip w) (x y : blockLevi w) :
    (revBlock hw x)⁻¹*revBlock hw y ∈ (bigK σ n).comap (blockLevi w).subtype ↔
      x*y⁻¹ ∈ (bigK σ n).comap (blockLevi w).subtype := by
  change (w*x.val⁻¹*w⁻¹)⁻¹*(w*y.val⁻¹*w⁻¹) ∈ bigK σ n ↔ x.val*y.val⁻¹ ∈ bigK σ n
  rw [show (w*x.val⁻¹*w⁻¹)⁻¹*(w*y.val⁻¹*w⁻¹) = w*(x.val*y.val⁻¹)*w⁻¹ by group]
  exact ((bigK _ _).mul_mem_cancel_right ((bigK _ _).inv_mem hw.compact)).trans
    ((bigK _ _).mul_mem_cancel_left hw.compact)

set_option maxHeartbeats 3800000 in
theorem row_exists (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w) (u : unip σ n) {S : Set (blockLevi w)}
    (hS : ∀ x : blockLevi w, ∃ m ∈ S, m⁻¹*x ∈ (bigK σ n).comap (blockLevi w).subtype) :
    ∃ m ∈ S, ∃ b, HasRow w u m b := by
  obtain ⟨g,a,h,hg,v,hv,k,hk,he⟩ := iwasawa_levi hdeg hσ (w*u.val)
  let x : blockLevi w := ⟨g,hg.block hw⟩
  obtain ⟨m,hm,h⟩ := hS x
  let c := m.val⁻¹*g
  have hc : c ∈ bigK σ n := h
  have hd : c ∈ blockLevi w := (blockLevi w).mul_mem ((blockLevi w).inv_mem m.property) x.property
  refine ⟨m,hm,⟨_,P_conjugates hd.1 hv⟩,c*k,(bigK _ _).mul_mem hc hk,?_⟩
  change w*u.val = m.val*(c*v*c⁻¹)*(c*k)
  rw [he]
  unfold c
  group

set_option maxHeartbeats 3800000 in
theorem row_unique (hdeg : Module.finrank (LaurentSeries k) K = 2) (hw : Flip w)
    {u u' b b' : unip σ n} {m m' : blockLevi w} (h : HasRow w u m b)
    (h' : HasRow w u' m' b') (hu : (u : unip σ n ⧸ rootCompact σ n) = u')
    (hm : m⁻¹*m' ∈ (bigK σ n).comap (blockLevi w).subtype → m = m') :
    (b : unip σ n ⧸ rootCompact σ n) = b' := by
  obtain ⟨y,hy,hy'⟩ := h
  obtain ⟨z,hz,hz'⟩ := h'
  let d := m.val⁻¹*m'.val
  have hd : d ∈ blockLevi w := (m⁻¹*m').property
  have hh : b.val⁻¹*d*b'.val ∈ bigK σ n := by
    have h₁ : u.val⁻¹*u'.val ∈ bigK σ n :=
      show u⁻¹*u' ∈ rootCompact σ n from QuotientGroup.eq.mp hu
    have hk := (bigK σ n).mul_mem ((bigK σ n).mul_mem hy h₁) ((bigK σ n).inv_mem hz)
    rw [show u.val⁻¹*u'.val = (w*u.val)⁻¹*(w*u'.val) by group,hy',hz'] at hk
    unfold d
    convert hk using 1 <;> group
  have he : d ∈ bigK σ n := by
    have H := P_conjugates ((blockLevi w).inv_mem hd).1 ((unip _ _).inv_mem b.property)
    apply block_compact hdeg hw hd ((unip _ _).mul_mem H b'.property)
    convert hh using 1 <;> group
  have e := hm he
  subst m'
  simp only [d,inv_mul_cancel,mul_one] at hh
  exact QuotientGroup.eq.mpr (show b⁻¹*b' ∈ rootCompact σ n from hh)
end UnitaryV4

namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (OpenAt Smooth SmoothRep Admissible CompactCoefficients factor parameter)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w t : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V} {l : ℕ} {e : unip σ n ≃* unip σ n}

abbrev Ncos (σ : K ≃ₐ[LaurentSeries k] K) (n : ℕ) := unip σ n ⧸ rootCompact σ n

set_option maxHeartbeats 3800000 in
theorem row_correspondence (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w) :
    ∃ E : Ncos σ n ≃ Ncos σ n, ∀ i,
      ∃ m : blockLevi w, ∃ b, HasRow w i.out m b ∧ (b : Ncos σ n) = E i := by
  classical
  let D := (bigK σ n).comap (blockLevi w).subtype
  obtain ⟨S,hL,hR,hsep⟩ := block_reps hdeg hσ hw
  let T := revBlock hw '' S
  have hT (x : blockLevi w) : ∃ y ∈ T, y⁻¹*x ∈ D := by
    obtain ⟨m,hm,hh⟩ := hR (revBlock hw x)
    refine ⟨_,⟨m,hm,rfl⟩,?_⟩
    have h := (switch_in_K hw (revBlock hw x) m).mpr hh
    rw [rev_invol hw x] at h
    simpa only [mul_inv_rev,inv_inv] using D.inv_mem h
  choose m hm b hb using fun i : Ncos σ n => row_exists hdeg hσ hw i.out hL
  choose z hz c hc using fun i : Ncos σ n => row_exists hdeg hσ hw i.out hT
  let A : Ncos σ n → Ncos σ n := fun i => b i
  let B : Ncos σ n → Ncos σ n := fun i => c i
  have hB (i) : B (A i) = i := by
    have e := row_unique hdeg hw (hc (A i))
      (reverse_row hw (hb i) (m' := revBlock hw (m i)) rfl)
      (show ((A i).out : Ncos σ n) = b i from QuotientGroup.out_eq' (A i))
    refine Eq.trans (e ?_) (QuotientGroup.out_eq' i)
    intro h
    obtain ⟨v,hv,hv'⟩ := hz (A i)
    rw [← hv'] at h ⊢
    exact congrArg (revBlock hw) (hsep _ hv _ (hm i) (.inr ((switch_in_K hw _ _).mp h)))
  have hA (i) : A (B i) = i := by
    have e := row_unique hdeg hw (hb (B i))
      (reverse_row hw (hc i) (m' := revBlock hw (z i)) rfl)
      (show ((B i).out : Ncos σ n) = c i from QuotientGroup.out_eq' (B i))
    refine Eq.trans (e ?_) (QuotientGroup.out_eq' i)
    intro h
    obtain ⟨v,hv,hv'⟩ := hz i
    rw [← hv',rev_invol hw v] at h ⊢
    exact hsep _ (hm (B i)) _ hv (.inl h)
  exact ⟨⟨A,B,hB,hA⟩,fun i => ⟨_,_,hb i,rfl⟩⟩
end UnitaryV4

namespace UnitaryV4
section CompactAverage

open ComplexConjugate

variable {G : Type} [Group G]

set_option maxHeartbeats 3800000 in
theorem representatives (C L : Subgroup G) (hi : (L.subgroupOf C).FiniteIndex) :
    ∃ (b : ℕ) (r : Fin b → G), (∀ i, r i ∈ C) ∧ (∃ i, r i ∈ L) ∧
      ∀ v ∈ C, ∀ F : G → ℂ, (∀ x, ∀ u ∈ L, F (x*u) = F x) →
        ∑ i, F (v * r i) = ∑ i, F (r i) := by
  classical
  let D := L.subgroupOf C
  let : Finite (C ⧸ D) := inferInstance
  let := Fintype.ofFinite (C ⧸ D)
  let E := (Fintype.equivFin (C ⧸ D)).symm
  refine ⟨_,fun i => (Quotient.out (E i)).val,fun i => (Quotient.out (E i)).property,?_,?_⟩
  · let o := ((1 : C) : C ⧸ D)
    refine ⟨E.symm o,?_⟩
    dsimp only
    rw [E.apply_symm_apply]
    have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' o).symm
    change (1 : C)⁻¹ * Quotient.out o ∈ D at h
    rw [inv_one,one_mul] at h
    exact h
  · intro v hv F hF
    let u : C := ⟨v,hv⟩
    let A : (C ⧸ D) ≃ (C ⧸ D) := MulAction.toPerm u
    have he (i : C ⧸ D) : F (v*(Quotient.out i).val) = F (Quotient.out (A i)).val := by
      have hh : (u*Quotient.out i)⁻¹ * Quotient.out (A i) ∈ D := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        change u • ((Quotient.out i : C) : C ⧸ D) = u • i
        rw [QuotientGroup.out_eq']
      have h := hF (v*(Quotient.out i).val) ((v*(Quotient.out i).val)⁻¹*(Quotient.out (A i)).val) hh
      rwa [mul_inv_cancel_left,eq_comm] at h
    simp only [he]
    exact ((E.trans A).sum_comp (fun i => F (Quotient.out i).val)).trans
      (E.sum_comp (fun i => F (Quotient.out i).val)).symm

end CompactAverage

end UnitaryV4

namespace HigherRank
open UnitaryV4 (parameter_conj)
section ConjLaurent

open Polynomial ComplexConjugate

variable {q : ℕ} {Q : Polynomial ℂ} {F G : ℂ → ℂ}

set_option maxHeartbeats 3800000 in
theorem conj_eval (Q : Polynomial ℂ) (q : ℕ) (s : ℂ) :
    (Q.map (starRingEnd ℂ)).eval (parameter q s) = conj (Q.eval (parameter q (conj s))) := by
  rw [eval_map,← eval₂_at_apply, ← parameter_conj,starRingEnd_self_apply]

set_option maxHeartbeats 3800000 in
theorem Laurent.conj (h : Laurent q F) :
    Laurent q (fun s => starRingEnd ℂ (F (starRingEnd ℂ s))) := by
  obtain ⟨j,P,hP⟩ := h
  refine ⟨j,P.map (starRingEnd ℂ),?_⟩
  intro s
  dsimp only
  rw [hP,map_mul,map_zpow₀,parameter_conj,starRingEnd_self_apply,conj_eval]

set_option maxHeartbeats 3800000 in
theorem WithDen.reflect (h : WithDen q Q F) :
    WithDen q (Q.map (starRingEnd ℂ)) (fun z => conj (F (conj z))) := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨_,hA.conj,?_⟩
  intro s hs
  rw [conj_eval] at hs
  have hn : Q.eval (parameter q (conj s)) ≠ 0 := fun h => hs (by rw [h,map_zero])
  dsimp only
  rw [he _ hn,map_div₀,conj_eval]

set_option maxHeartbeats 3800000 in
theorem WithDen.enlarge (h : WithDen q Q F) (hq : 1 < q) (R : Polynomial ℂ) :
    WithDen q (Q*R) F := by
  obtain ⟨A,hA,he⟩ := h
  have hr : Laurent q (fun s => R.eval (parameter q s)) := ⟨0,R,by simp⟩
  refine ⟨_,hA.mul hr hq,?_⟩
  intro s hs
  rw [eval_mul] at hs
  rw [he s (left_ne_zero_of_mul hs), eval_mul, mul_div_mul_right _ _ (right_ne_zero_of_mul hs)]

set_option maxHeartbeats 3800000 in
theorem WithDen.sum {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (hq : 1 < q)
    (h : ∀ i, WithDen q Q (f i)) : WithDen q Q (fun s => ∑ i ∈ t, f i s) := by
  choose A hA he using h
  refine ⟨_, Laurent.sum t A hA hq, ?_⟩
  intro s hs
  dsimp only
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => he i s hs)

set_option maxHeartbeats 3800000 in
theorem reflect_agree (hF : WithDen q Q F) (hG : WithDen q Q G)
    (hq : 1 < q) (R : ℝ) (h : ∀ s : ℂ, R < s.re → F s = conj (G (conj s)))
    (s : ℂ) (hs : Q.eval (parameter q s) ≠ 0) (hs' : Q.eval (parameter q (conj s)) ≠ 0) :
    F s = conj (G (conj s)) := by
  have h₁ := hF.enlarge hq (Q.map (starRingEnd ℂ))
  have h₂ := hG.reflect.enlarge hq Q
  rw [mul_comm] at h₂
  have hh : (Q*Q.map (starRingEnd ℂ)).eval (parameter q s) ≠ 0 := by
    rw [eval_mul,conj_eval]
    exact mul_ne_zero hs (fun e => hs' (by simpa using congrArg (starRingEnd ℂ) e))
  have hn : Q*Q.map (starRingEnd ℂ) ≠ 0 := fun he => hh (by rw [he,eval_zero])
  exact h₁.agree h₂ hq hn R h s hh

end ConjLaurent

end HigherRank
namespace UnitaryV4
open Matrix hiding mul_inv_rev inv_inj zpow_neg zpow_mul
open HigherRank (OpenAt Smooth SmoothRep Admissible CompactCoefficients factor parameter)
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra (LaurentSeries k) K]
  [Module.Finite (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K]
  {σ : K ≃ₐ[LaurentSeries k] K} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {τ : smallGroup σ n →* (V ≃ₗ[ℂ] V)} {χ ψ : Kˣ →* ℂˣ} {f : ℂ → bigU σ n → V}
  {w t : bigU σ n} {Q : Polynomial ℂ} {M : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}
  {s : ℂ} {F B : bigU σ n → V} {l : ℕ} {e : unip σ n ≃* unip σ n}

open ComplexConjugate
open HigherRank (WithDen Laurent)
variable {b : ℕ} {r : Fin b → bigU σ n} {f' : ℂ → bigU σ n → V}
  {M' : (ℂ → bigU σ n → V) → ℂ → bigU σ n → V}

set_option maxHeartbeats 3800000 in
theorem hermitian_form (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (hp : ∀ v, v ≠ 0 → 0 < (H v v).re ∧ (H v v).im = 0)
    (x y : V) : conj (H x y) = H y x := by
  have h (u) : (H u u).im = 0 := by
    by_cases hu : u = 0
    · simp [hu]
    exact (hp u hu).2
  have h1 := h (x+y)
  have h2 := h (x+Complex.I • y)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_smulₛₗ,
    smul_eq_mul, Complex.conj_I, neg_mul, Complex.add_im, Complex.neg_im,
    Complex.I_mul_im,Complex.I_mul_re,Complex.add_re,h] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re];linarith
  · rw [Complex.conj_im];linarith

set_option maxHeartbeats 3800000 in
theorem dual_phase (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (a : Kˣ) (x : ℂ) :
    inducing ψ k n (conj x) (flipUnit σ a⁻¹) = conj (inducing χ k n x a) := by
  let b := Units.map σ.toRingHom.toMonoidHom a
  have hb : flipUnit σ a⁻¹ = b := by unfold flipUnit;rw [map_inv,inv_inv]
  have he : (ψ b : ℂ) = conj (χ a : ℂ) := by
    rw [← Complex.inv_eq_conj (hχ a), ← Units.val_inv_eq_inv_val, dual_revert hdeg hψ, inv_inv]
  have harg := Complex.arg_ofReal_of_nonneg (absK_pos k a).le
  have hh' := Complex.cpow_conj (absK k a : ℂ) (x + ((↑(n+1 : ℕ) : ℂ)/2))
    (by rw [harg]; exact Real.pi_pos.ne)
  have hpow : (absK k b : ℂ) ^ (conj x + ((↑(n+1 : ℕ) : ℂ)/2)) =
      conj ((absK k a : ℂ) ^ (x + ((↑(n+1 : ℕ) : ℂ)/2))) := by
    unfold b
    rw [absK_sigma hdeg hσ]
    simpa [map_ofNat] using hh'
  rw [inducing,inducing,hb,he,hpow,map_mul]

set_option maxHeartbeats 3800000 in
noncomputable def pairingSum (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ)) (r : Fin b → bigU σ n)
    (f f' : ℂ → bigU σ n → V) (s : ℂ) := ∑ i, H (f s (r i)) (f' 0 (r i))

set_option maxHeartbeats 3800000 in
noncomputable def pairingRow (w : bigU σ n)
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ)) (r : Fin b → bigU σ n)
    (f f' : ℂ → bigU σ n → V) (s : ℂ) (u : unip σ n) :=
  ∑ i, H (f s (w*u.val*r i)) (f' 0 (r i))

set_option maxHeartbeats 3800000 in
theorem row_constant (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (hr : ∀ i, r i ∈ bigK σ n)
    (hperm : ∀ v ∈ bigK σ n, ∀ F : bigU σ n → ℂ, FixedAt σ F l →
      ∑ i, F (v * r i) = ∑ i, F (r i))
    (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (hL : ∀ z, FixedAt σ (f z) l) (hL' : ∀ z, FixedAt σ (f' z) l)
    (s : ℂ) (x y : unip σ n) (hxy : x⁻¹*y ∈ rootCompact σ n) :
    pairingRow w H r f f' s x = pairingRow w H r f f' s y := by
  let d : unip σ n := x⁻¹*y
  let A := fun g => H (f s (w*x.val*g)) (f' 0 g)
  have hA : FixedAt σ A l := by
    intro g b hb
    unfold A
    rw [hL' 0 _ _ hb,← mul_assoc,hL s _ _ hb]
  have h := hperm d.val hxy A hA
  have he (i) : A (d.val*r i) = H (f s (w*y.val*r i)) (f' 0 (r i)) := by
    unfold A
    rw [(hf'.induced 0).unip d,show w*x.val*(d.val*r i) = w*y.val*r i by
      unfold d;rw [Subgroup.coe_mul,Subgroup.coe_inv];group]
  simp only [he] at h
  exact h.symm

set_option maxHeartbeats 3800000 in
theorem row_duality (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w)
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (hp : ∀ v, v ≠ 0 → 0 < (H v v).re ∧ (H v v).im = 0)
    (hinv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hr : ∀ i, r i ∈ bigK σ n)
    (hperm : ∀ v ∈ bigK σ n, ∀ F : bigU σ n → ℂ, FixedAt σ F l →
      ∑ i, F (v * r i) = ∑ i, F (r i))
    (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (hL : ∀ z, FixedAt σ (f z) l) (hL' : ∀ z, FixedAt σ (f' z) l)
    (s : ℂ) {u v : unip σ n} {m : blockLevi w} (hpv : HasRow w u m v) :
    pairingRow w H r f f' s u = conj (pairingRow w H r f' f (conj s) v) := by
  obtain ⟨a,h,hm⟩ := block_shape hdeg hw m.property
  obtain ⟨y,hy,he⟩ := hpv
  have hm' := hw.conj_levi hdeg (block_inv hdeg hw hm)
  let A := fun g => H (f' (conj s) (w*v.val*g)) (f 0 g)
  have hA : FixedAt σ A l := by
    intro g b hb
    unfold A
    rw [hL 0 _ _ hb,← mul_assoc,hL' _ _ _ hb]
  change _ = conj (∑ i, A (r i))
  rw [← hperm y hy A hA,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold A
  have hr' : w*v.val*(y*r i) = (w*m.val⁻¹*w⁻¹)*u.val*r i := by
    calc
      _ = w*m.val⁻¹*(m.val*v.val*y)*r i := by group
      _ = _ := by rw [← he,hw.inv];group
  rw [hermitian_form H hp,hr',he,mul_assoc (m.val*v.val),
      hf.induced s _ _ _ hm _ v.property,hf'.induced (conj s) _ _ _ hm' _ u.property,
      hf.2.2 s 0 _ ((bigK _ _).mul_mem hy (hr i)),hf'.2.2 (conj s) 0 _ (hr i),
      dual_phase hdeg hσ hχ hψ,map_smul,LinearMap.smul_apply,map_smulₛₗ,
      starRingEnd_self_apply]
  have hH (x y : V) : H (τ h x) y = H x (τ h⁻¹ y) := by
    have h' := hinv h x (τ h⁻¹ y)
    rw [HigherRank.rep_mul,mul_inv_cancel,map_one] at h'
    exact h'
  rw [hH]

set_option maxHeartbeats 3800000 in
theorem pairing_rational (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (hinv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (hM : Operator τ w χ Q M) (hf : Flat τ χ f) (r : Fin b → bigU σ n)
    (f' : ℂ → bigU σ n → V) :
    WithDen (Fintype.card k) Q (pairingSum H r (M f) f') :=
  HigherRank.WithDen.sum Finset.univ (fun i s => H (M f s (r i)) (f' 0 (r i)))
    Fintype.one_lt_card (fun i =>
      hM.withDen hf _ _ (HigherRank.test_smooth H hinv sm (f' 0 (r i))))

set_option maxHeartbeats 3800000 in
theorem pairing_series (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (hinv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (hM : Operator τ w χ Q M)
    (hr : ∀ i, r i ∈ bigK σ n)
    (hperm : ∀ v ∈ bigK σ n, ∀ F : bigU σ n → ℂ, FixedAt σ F l →
      ∑ i, F (v * r i) = ∑ i, F (r i))
    (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (hL : ∀ z, FixedAt σ (f z) l) (hL' : ∀ z, FixedAt σ (f' z) l)
    : ∃ R : ℝ, ∀ s : ℂ, R < s.re →
      HasSum (fun i : Ncos σ n => pairingRow w H r f f' s i.out) (pairingSum H r (M f) f' s) := by
  choose z hz using fun j => hM.at_level hf hdeg hσ (r j) (m := l) (compact_fixed hL (hr j))
  obtain ⟨R,hR⟩ := (Set.finite_range z).bddAbove
  refine ⟨R,fun s hs => ?_⟩
  let C := rootCompact σ n
  let D := rootLevel σ n l
  have hdc : D ≤ C := fun _ h => (show _ ∈ congruence σ n (tpow k K l) from h).1
  have hfi := congruence_finite_index σ n (tpow_mem k K l) (tpow_ne k K l)
  have hAD : C.Commensurable D := by
    have h' : (bigK σ n).Commensurable (congruence σ n (tpow k K l)) :=
      ⟨⟨by rw [Subgroup.relIndex_eq_one.mpr (congruence_le _ _ _)]; decide⟩, ⟨hfi.index_ne_zero⟩⟩
    exact h'.comap (unip σ n).subtype
  have hcc : C.Commensurable C := hAD.trans hAD.symm
  have h : HasSum (fun i : Ncos σ n => ratio C C * pairingRow w H r f f' s i.out)
      (pairingSum H r (M f) f' s) := by
    apply (quotient_sum_refine hcc hdc hAD.2.relIndex_ne_zero _
      (row_constant H hr hperm hf hf' hL hL' s) _).mpr
    simp only [pairingRow,Finset.mul_sum]
    have hj (j : Fin b) : HasSum (fun i : Cells σ n l =>
        ratio (rootCompact σ n) (rootLevel σ n l) * H (f s (w*i.out.val*r j)) (f' 0 (r j)))
        (H (M f s (r j)) (f' 0 (r j))) := by
      let φ := H.flip (f' 0 (r j))
      have hφ : Smooth (OpenAt k (smallGroup σ n)) τ φ :=
        HigherRank.test_smooth H hinv sm _
      exact hz j s ((hR (Set.mem_range_self j)).trans_lt hs) φ hφ
    exact hasSum_sum (s := Finset.univ) (fun j _ => hj j)
  simpa only [ratio_self,one_mul] using h

set_option maxHeartbeats 3800000 in
theorem exact_adjoint (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w)
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (hp : ∀ v, v ≠ 0 → 0 < (H v v).re ∧ (H v v).im = 0)
    (hinv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hM : Operator τ w χ Q M) (hM' : Operator τ w ψ Q M')
    (hr : ∀ i, r i ∈ bigK σ n)
    (hperm : ∀ v ∈ bigK σ n, ∀ F : bigU σ n → ℂ, FixedAt σ F l →
      ∑ i, F (v * r i) = ∑ i, F (r i))
    (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (hL : ∀ z, FixedAt σ (f z) l) (hL' : ∀ z, FixedAt σ (f' z) l)
    (s : ℂ) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (hs' : Q.eval (parameter (Fintype.card k) (conj s)) ≠ 0) :
    pairingSum H r (M f) f' s = conj (pairingSum H r (M' f') f (conj s)) := by
  have hq := Fintype.one_lt_card (α := k)
  obtain ⟨R,hR⟩ := pairing_series hdeg hσ H hinv sm hM hr hperm hf hf' hL hL'
  obtain ⟨S,hS⟩ := pairing_series hdeg hσ H hinv sm hM' hr hperm hf' hf hL' hL
  refine HigherRank.reflect_agree (pairing_rational H hinv sm hM hf r f')
    (pairing_rational H hinv sm hM' hf' r f) hq (max R S) ?_ s hs hs'
  intro z hz
  have h₁ := hR z ((le_max_left R S).trans_lt hz)
  have h₂ := hS (conj z) (by rw [Complex.conj_re];exact (le_max_right R S).trans_lt hz)
  obtain ⟨E,hE⟩ := row_correspondence hdeg hσ hw
  have h₃ := E.hasSum_iff.mpr (h₂.map (starRingEnd ℂ) Complex.continuous_conj)
  refine h₁.unique ?_
  convert h₃ using 1
  funext i
  obtain ⟨m,v,hv,he⟩ := hE i
  change pairingRow w H r f f' z i.out = conj (pairingRow w H r f' f (conj z) (E i).out)
  rw [row_duality hdeg hσ hw H hp hinv hχ hψ hr hperm hf hf' hL hL' z hv]
  exact congrArg (starRingEnd ℂ) (row_constant H hr hperm hf' hf hL' hL (conj z) v _
    (QuotientGroup.eq.mp (he.trans (QuotientGroup.out_eq' (E i)).symm)))

set_option maxHeartbeats 3800000 in
theorem nonzero_image (hdeg : Module.finrank (LaurentSeries k) K = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hw : Flip w)
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (hp : ∀ v, v ≠ 0 → 0 < (H v v).re ∧ (H v v).im = 0)
    (hinv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hM : Operator τ w χ Q M) (hM' : Operator τ w ψ Q M')
    (s : ℂ) (hcon : conj s = -s) (hs : Q.eval (parameter (Fintype.card k) s) ≠ 0)
    (hs' : Q.eval (parameter (Fintype.card k) (-s)) ≠ 0)
    (hf : Flat τ χ f) (hf' : Flat τ ψ f')
    (hL : ∀ z, FixedAt σ (f z) l) (hL' : ∀ z, FixedAt σ (f' z) l)
    (he : f' (-s) = M f s) (hne : M f s 1 ≠ 0) : M' f' (-s) ≠ 0 := by
  intro hz
  have hi := congruence_finite_index σ n (tpow_mem k K l) (tpow_ne k K l)
  obtain ⟨b,r,hr,⟨j,hj⟩,hperm⟩ := representatives _ _ hi
  have h := exact_adjoint hdeg hσ hw H hp hinv sm hχ hψ hM hM' hr (l := l) hperm
    hf hf' hL hL' s hs (by rw [hcon]; exact hs')
  rw [hcon] at h
  have hzero : ∑ i, H (f' (-s) (r i)) (f' (-s) (r i)) = 0 := by
    have hh (i) : f' 0 (r i) = f' (-s) (r i) := hf'.2.2 _ _ _ (hr i)
    simpa only [pairingSum,hh,← he,hz,Pi.zero_apply,map_zero,LinearMap.zero_apply,
      Finset.sum_const_zero] using h
  have hsum : ∑ i, (H (f' (-s) (r i)) (f' (-s) (r i))).re = 0 := by
    simpa only [Complex.re_sum,Complex.zero_re] using congrArg Complex.re hzero
  have pos (v : V) : 0 ≤ (H v v).re := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hp v hv).1.le
  have hj' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (i : Fin b) (_ : i ∈ Finset.univ) => pos (f' (-s) (r i)))).mp hsum j (Finset.mem_univ _)
  have hj₀ : f' (-s) (r j) = M f s 1 := by
    have t := hL' (-s) 1 _ hj
    rw [one_mul] at t
    exact t.trans (congrFun he _)
  rw [hj₀] at hj'
  exact (hp _ hne).1.ne' hj'

open Polynomial

set_option maxHeartbeats 3800000 in
theorem pl_scalar
    (ho : Fintype.card k % 2 = 1) (hdeg : Module.finrank (LaurentSeries k) K = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hw : Flip w)
    (H : V →ₗ[ℂ] (V →ₗ⋆[ℂ] ℂ))
    (hp : ∀ v, v ≠ 0 → 0 < (H v v).re ∧ (H v v).im = 0)
    (hinv : ∀ h : smallGroup σ n, ∀ v w : V, H (τ h v) (τ h w) = H v w)
    (sm : SmoothRep (OpenAt k (smallGroup σ n)) τ)
    (adm : Admissible (OpenAt k (smallGroup σ n)) τ)
    (cpt : CompactCoefficients (smallCompact σ n) (OpenAt k (smallGroup σ n)) τ)
    (irr : HigherRank.Simple τ)
    (hχ : ∀ a : Kˣ, ‖(χ a : ℂ)‖ = 1)
    (hψ : ∀ a, ψ a = (χ (Units.map σ.toRingHom.toMonoidHom a))⁻¹)
    (hsm : ∃ r : ℕ, 1 ≤ r ∧ ∀ a : Kˣ,
      (∃ y ∈ ints k K, a.val = 1 + tpow k K r * y) → χ a = 1)
    (hQ : Q ≠ 0) (hd : factor (χ (squareT k K) : ℂ) ∣ Q)
    (hd' : factor (ψ (squareT k K) : ℂ) ∣ Q)
    (hM : Operator τ w χ Q M) (hM' : Operator τ w ψ Q M') :
    HigherRank.Composition (Fintype.card k) (bigK σ n) (Flat τ χ) (Flat τ ψ) Q M M' := by
  classical
  let : Nontrivial V := irr.1
  have pos (x : V) (hx : x ≠ 0) := (hp x hx).1
  have sep (x y : V) := HigherRank.smooth_separates H pos hinv sm (x := x) (y := y)
  obtain ⟨v,hv0⟩ := exists_ne (0 : V)
  let a₀ := H v v
  have ha₀ : a₀ ≠ 0 := fun e => (pos v hv0).ne' (by rw [show H v v = 0 from e];rfl)
  let φ : V →ₗ[ℂ] ℂ := a₀⁻¹ • H.flip v
  have hφ : φ v = 1 := inv_mul_cancel₀ ha₀
  have hφ' : Smooth (OpenAt k (smallGroup σ n)) τ φ := by
    obtain ⟨L,hL,hh⟩ := HigherRank.test_smooth H hinv sm v
    exact ⟨L,hL,fun h h' x => by simp only [φ,LinearMap.smul_apply,hh _ h']⟩
  obtain ⟨l,f,hl,hf,hL,hv',hZ⟩ := test_vector ho hdeg hσ hw sm hsm v
  let q := Fintype.card k
  let a := (ψ (squareT k K) : ℂ)
  have hu : ‖a‖ = 1 := by unfold a;rw [hψ,Units.val_inv_eq_inv_val,norm_inv,hχ,inv_one]
  let R : Polynomial ℂ := Q * (X^4 - C a)
  have hR : R ≠ 0 := mul_ne_zero hQ (by
    intro h
    have h' := congrArg (eval 0) h
    have ha : a ≠ 0 := (ψ _).ne_zero
    simp [ha] at h')
  obtain ⟨j,P,hP⟩ := composite_formula ho hdeg hσ hw sm cpt adm hQ hu hd' hM hM' hf hl φ hφ'
  let γ := fun s => parameter q s ^ j * (P.eval (parameter q s) / R.eval (parameter q s))
  have hh (s : ℂ) (hs : Q.eval (parameter q s) ≠ 0) (hs' : Q.eval (parameter q (-s)) ≠ 0) :
      ∀ A, Flat τ χ A → ∀ B, Flat τ ψ B → (∀ x ∈ bigK σ n, B (-s) x = M A s x) →
        ∀ g, M' B (-s) g = γ s • A s g := by
    obtain ⟨z,hz⟩ := regular_scalar H pos hinv sm adm cpt irr ho hdeg hσ hw hχ hψ
      hQ hd hd' hM hM' hs hs'
    obtain ⟨f',hf',he,hL'⟩ := hM.lift hf ho hdeg hσ hw sm cpt sep hχ hψ hQ hd (by omega) hL hs
    have heq := hP s hs hs' f' hf' he hL'
    rw [hz f hf f' hf' (fun x _ => congrFun he x), hv', map_smul, smul_eq_mul, hφ, mul_one] at heq
    exact (show z = γ s from heq) ▸ hz
  refine ⟨j,P,R,?_,hR,fun A hA s hs hs' _ => hh s hs (by
    rw [parameter, neg_neg]; exact hs') A hA⟩
  intro hzero
  obtain ⟨s,hcon,hs,hs'⟩ := axis_regular (q := q) Fintype.one_lt_card hQ
  obtain ⟨f',hf',he,hL'⟩ := hM.lift hf ho hdeg hσ hw sm cpt sep hχ hψ hQ hd (by omega) hL hs
  have hne : M f s 1 ≠ 0 := by
    rw [test_value hdeg hσ hQ hM sep hf hL hv' hZ hs]
    exact smul_ne_zero (rootWeight_ne σ n l) hv0
  apply nonzero_image hdeg hσ hw H hp hinv sm hχ hψ hM hM' s hcon hs hs' hf hf' hL hL' he hne
  funext g
  rw [hh s hs hs' f hf f' hf' (fun x _ => congrFun he x)]
  simp [γ,hzero]

end UnitaryV4
