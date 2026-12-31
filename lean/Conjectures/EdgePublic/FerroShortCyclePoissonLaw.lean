import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveSpinDeficit
import Conjectures.EdgePublic.FerroMicroscopicEndpointEntropy
import Conjectures.EdgePublic.FerroCycleTiltPartition

/- 短圈的联合泊松律：逐色截断的扇区极限，牛顿型去圈恒等式给出阶乘矩，再用邦费罗尼不等式夹逼。热核、扇区界与计数引理来自已验证模块 FerroDiffusiveSpinDeficit、FerroMicroscopicEndpointEntropy、FerroCycleTiltPartition。 -/

section
namespace FCT
open Matrix FDD FME Filter Topology

section one
variable {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι] [Subsingleton ι] {r : ℕ} (b : X → ι) (z : Fin (r+1))

/-- 逐色截断扇区。 -/
def nM (V : ℕ) (m : Fin (r+1) → ℕ) : Fin (r+1) → ℕ := fun c => if c = z then V - ∑ d ∈ Finset.univ.erase z, m d else m c

lemma nM_sum (V : ℕ) (m : Fin (r+1) → ℕ) (h : ∑ d ∈ Finset.univ.erase z, m d ≤ V) : ∑ c, nM z V m c = V := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have : ∑ c ∈ Finset.univ.erase z, nM z V m c = ∑ d ∈ Finset.univ.erase z, m d :=
    Finset.sum_congr rfl fun c hc => by simp [nM, Finset.ne_of_mem_erase hc]
  rw [this]; simp only [nM, ite_true]; omega

lemma nM_uni (V : ℕ) (m n : Fin (r+1) → ℕ) (h : ∑ c, n c = V) (hc : ∀ c, c ≠ z → n c = m c) : n = nM z V m := by
  funext c
  by_cases h1 : c = z
  · subst h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), Finset.sum_congr rfl fun d hd => hc d (Finset.ne_of_mem_erase hd)] at h
    simp only [nM, ite_true]; exact Nat.eq_sub_of_add_eq h
  · rw [hc c h1]; simp [nM, h1]

lemma nM_le (V : ℕ) (m n : Fin (r+1) → ℕ) (h : ∑ c, n c = V) (hc : ∀ c, m c ≤ n c) : n z + ∑ d ∈ Finset.univ.erase z, m d ≤ V := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at h
  have h1 : ∑ d ∈ Finset.univ.erase z, m d ≤ ∑ d ∈ Finset.univ.erase z, n d := Finset.sum_le_sum fun c _ => hc c
  omega

lemma co_cnt (B : ι) (n : Fin (r+1) → ℕ) (f : Wd X r → ℝ) (hf : ∀ w, f w ≠ 0 → cnt b w = fun _ => n) (v : Wd X r)
    (hv : co b (fun _ => z) f v ≠ 0) (c : Fin (r+1)) (hc : c ≠ z) : cnt b v B c ≤ n c := by
  classical
  rw [co_eq] at hv
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have h1 : le1 b (fun _ => z) v w := by by_contra h; exact hw (ite_eq_right h)
  rw [ite_eq_left h1] at hw
  have h2 := congrFun (congrFun (hf w hw) B) c
  rw [← h2]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨-, a1, a2⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a1, ?_⟩
  rw [← a2]
  exact h1 x (by rw [a2]; exact hc)

lemma climbM (B : ι) (n m : Fin (r+1) → ℕ) (f : Wd X r → ℝ) (hf : ∀ w, f w ≠ 0 → cnt b w = fun _ => n) (hm : ∀ c, m c ≤ n c) :
    ∀ (k : ℕ) (v : Wd X r), co b (fun _ => z) f v ≠ 0 → (∀ c, c ≠ z → cnt b v B c ≤ m c) → ∑ c ∈ Finset.univ.erase z, (m c - cnt b v B c) = k →
      ∃ v', cnt b v' = (fun _ => nM z (Fintype.card X) m) ∧ co b (fun _ => z) f v' ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro v hv h1 h2
    refine ⟨v, ?_, hv⟩
    funext B'
    rw [Subsingleton.elim B' B]
    refine nM_uni z _ m _ (tot_eq b v B) fun c hc => ?_
    have := Finset.sum_eq_zero_iff.mp h2 c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    have := h1 c hc
    omega
  | succ k ih =>
    intro v hv h1 h2
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c ∈ Finset.univ.erase z, (m c - cnt b v B c) ≠ 0 by omega)
    have haz := Finset.ne_of_mem_erase ha
    have hr := raise b (fun _ => z) (fun _ => n) f hf v B a haz
    have hpos : (n a:ℝ) - cnt b v B a ≠ 0 := by
      have : cnt b v B a < n a := by have := hm a; omega
      have : (cnt b v B a:ℝ) < n a := by exact_mod_cast this
      linarith
    obtain ⟨y, hy, hy2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hr]; exact mul_ne_zero hpos hv :
      ∑ y ∈ Finset.univ.filter (fun y => b y = B ∧ v y = z), co b (fun _ => z) f (Function.update v y a) ≠ 0)
    have hvy := (Finset.mem_filter.mp hy).2.2
    have hu : ∀ c, c ≠ z → cnt b (Function.update v y a) B c = cnt b v B c + if c = a then 1 else 0 := fun c hc =>
      cnt_upd b v y B c a (by rw [hvy]; exact hc)
    refine ih (Function.update v y a) hy2 (fun c hc => ?_) ?_
    · rw [hu c hc]
      split_ifs with h
      · subst h; omega
      · exact h1 c hc
    · rw [← Finset.add_sum_erase _ _ ha] at h2 ⊢
      rw [hu a haz]
      simp only [ite_true]
      rw [Finset.sum_congr rfl fun c hc => by
        rw [hu c (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)), ite_eq_right (Finset.ne_of_mem_erase hc)]]
      simp only [az]
      omega

variable {I : Type} [Fintype I] (τ : I → Equiv.Perm X) (hτ : ∀ i, ∃ a b, τ i = Equiv.swap a b)

include hτ in
lemma lowM (B : ι) (m n : Fin (r+1) → ℕ) (hz : ∀ c, n c ≤ n z) (hn : ∑ c, n c = Fintype.card X) (hm : ∀ c, m c ≤ n c) (s : ℝ) :
    trace (Sn b (fun _ => nM z (Fintype.card X) m) * hk (GW r τ) s) ≤ trace (Sn b (fun _ => n) * hk (GW r τ) s) := by
  have h1 := nM_le z _ m n hn hm
  refine mono b z τ hτ B n hz s (Fintype.card X - ∑ d ∈ Finset.univ.erase z, m d - n z) _ (fun c hc => ?_) ?_ ?_
  · simp only [nM, hc, ite_false]; exact hm c
  · rw [nM_sum z _ _ (by omega), hn]
  · simp only [nM, ite_true]; omega

include hτ in
/-- 逐色截断上界。 -/
lemma upM (B : ι) (n : Fin (r+1) → ℕ) (hz : ∀ c, n c ≤ n z) (hn : ∑ c, n c = Fintype.card X) (hX : 0 < Fintype.card X)
    {J : ℕ} (hJ0 : 0 < J) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ x, x ⬝ᵥ (((1/2:ℝ) • GW r τ + η • KW r b) *ᵥ x) ≤ x ⬝ᵥ (GW r τ *ᵥ x)) {β : ℝ} (hβ : 0 ≤ β) :
    trace (Sn b (fun _ => n) * hk (GW r τ) β) ≤ trace (Sn b (fun _ => nM z (Fintype.card X) fun c => min J (n c)) * hk (GW r τ) β) +
      Real.exp (-(η*β*((Fintype.card X:ℝ)/(r+1)))*J) * trace (Sn b (fun _ => n) * hk (GW r τ) (β/2)) := by
  have hb : ∀ i x, b (τ i x) = b x := fun i x => Subsingleton.elim _ _
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℝ, v0 = (Fintype.card X:ℝ)/(r+1) := ⟨_, rfl⟩
  have hXp : (0:ℝ) < Fintype.card X := by exact_mod_cast hX
  have hv0p : 0 < v0 := by rw [hv0]; positivity
  have hJp : (0:ℝ) < J := by exact_mod_cast hJ0
  obtain ⟨T, hT⟩ : ∃ T, T = nM z (Fintype.card X) fun c => min J (n c) := ⟨_, rfl⟩
  rw [← hv0, ← hT]
  have hv : ∀ x, v0 ≤ (fun _ : ι => n) (b x) z := by
    intro x
    have : ∑ c, n c ≤ (r+1) * n z := (Finset.sum_le_card_nsmul _ _ _ fun c _ => hz c).trans (le_of_eq (by simp))
    rw [hn] at this
    rw [hv0, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast this
  obtain ⟨W, N, hW⟩ := win (KW r b) (GW_tr _ (bs_sw b)) (GW_psd _ (bs_sw b)) (show 0 < J*v0 by positivity)
  have e : ∀ s, trace (Sn b (fun _ => n) * hk (GW r τ) s) = ∑ I ∈ Finset.range N, trace (Sn b (fun _ => n) * W I * hk (GW r τ) s) := by
    intro s
    rw [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hW.one, mul_one]
  have hKS : KW r b * Sn b (fun _ => n) = Sn b (fun _ => n) * KW r b := Sn_comm (bs b) b (bs_pres b) _
  have hnn : ∀ I s, 0 ≤ trace (Sn b (fun _ => n) * W I * hk (GW r τ) s) := by
    intro I s
    have hSW : Sn b (fun _ => n) * W I = W I * Sn b (fun _ => n) := hW.comm _ hKS.symm I
    refine tr_nonneg _ (GW_tr τ hτ) _ ?_ ?_ s
    · rw [transpose_mul, hW.tr, show (Sn b fun _ => n)ᵀ = Sn b fun _ => n from Pc_tr _, hSW]
    · calc Sn b (fun _ => n) * W I * (Sn b (fun _ => n) * W I) = Sn b (fun _ => n) * (W I * Sn b (fun _ => n)) * W I := by simp only [Matrix.mul_assoc]
        _ = (Sn b (fun _ => n) * Sn b (fun _ => n)) * (W I * W I) := by rw [← hSW]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hW.sq, show Sn b (fun _ => n) * Sn b (fun _ => n) = Sn b (fun _ => n) from Pc_sq _]
  have h0 : trace (Sn b (fun _ => n) * W 0 * hk (GW r τ) β) ≤ trace (Sn b (fun _ => T) * hk (GW r τ) β) := by
    refine wproj τ hτ b hb (fun _ => z) (fun _ => n) hW 0 (fun w => cnt b w = fun _ => T)
      (fun σ hσ w => by rw [cnt_inv b σ hσ]) (fun f κ hf0 hf hκ hlt => ?_) β
    obtain ⟨v, hv1, hv2⟩ := level b (fun _ => z) (fun _ => n) f hf hf0 κ hκ v0 hv
    have h3 : v0 * (nz b (fun _ => z) v).card < v0 * J := by
      have : ((0:ℕ):ℝ) + 1 = 1 := by norm_num
      rw [this, one_mul] at hlt; linarith
    have h4 : (nz b (fun _ => z) v).card < J := by exact_mod_cast lt_of_mul_lt_mul_left h3 hv0p.le
    rw [hT]
    refine climbM b z B n _ f hf (fun c => min_le_right _ _) _ v hv1 (fun c hc => le_min ?_ (co_cnt b z B n f hf v hv1 c hc)) rfl
    refine le_trans (Finset.card_le_card fun x hx => ?_) h4.le
    obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx2]; exact hc⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(η*β*v0)*J) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE, e β, e (β/2), Finset.mul_sum]
  have h1 : ∀ I ∈ Finset.range N, trace (Sn b (fun _ => n) * W I * hk (GW r τ) β) ≤
      (if I = 0 then trace (Sn b (fun _ => T) * hk (GW r τ) β) else 0) + E * trace (Sn b (fun _ => n) * W I * hk (GW r τ) (β/2)) := by
    intro I _
    have hn1 := mul_nonneg hE0.le (hnn I (β/2))
    split_ifs with hI
    · subst hI; linarith
    · rw [zero_add]
      refine (wdec τ hτ b hb (fun _ => n) τ hτ hb hW hη hc hβ I).trans (mul_le_mul_of_nonneg_right ?_ (hnn I _))
      rw [hE]
      refine Real.exp_le_exp.mpr ?_
      have hI1 : (1:ℝ) ≤ I := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hI
      have : 0 ≤ η*β*v0*J := by positivity
      nlinarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · refine tr_nonneg _ (GW_tr τ hτ) _ (Pc_tr _) (Pc_sq _) β

end one
end FCT
end

section
namespace FCT
open Matrix FDD FME Filter Topology

section lab
variable {X : Type} [Fintype X] [DecidableEq X] {r p : ℕ} (z : Fin (r+1)) (m : Fin (r+1) → ℕ) (e : Fin p ≃ (c : {c : Fin (r+1) // c ≠ z}) × Fin (m c.1))

open Classical in
noncomputable def pkM (P : Fin p → Prop) : Fin (r+1) := if h : ∃ k, P k then ((e h.choose).1 : Fin (r+1)) else z

/-- 标号元组对应的颜色词。 -/
noncomputable def wdM (y : Fin p → X) : Wd X r := fun x => pkM z m e fun k => y k = x

lemma wd_appM (y : Fin p → X) (hy : Function.Injective y) (k : Fin p) : wdM z m e y (y k) = (e k).1 := by
  have h : ∃ k', y k' = y k := ⟨k, rfl⟩
  unfold wdM pkM
  rw [dite_eq_left h, hy h.choose_spec]

lemma wd_outM (y : Fin p → X) (x : X) (h : ¬ ∃ k, y k = x) : wdM z m e y x = z := by
  unfold wdM pkM
  rw [dite_eq_right h]

lemma wd_swapM (y : Fin p → X) (σ : Equiv.Perm X) (hσ : ∀ x, σ (σ x) = x) : wdM z m e (fun k => σ (y k)) = wdM z m e y ∘ σ := by
  funext x
  unfold wdM
  change pkM z m e _ = pkM z m e _
  congr 1
  funext k
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, hσ]
  · change σ (y k) = x
    rw [h, hσ]

/-- 保色标号置换。 -/
def rhM (ρ : (c : {c : Fin (r+1) // c ≠ z}) → Equiv.Perm (Fin (m c.1))) : Equiv.Perm (Fin p) := (e.trans (Equiv.sigmaCongrRight ρ)).trans e.symm

lemma rh_appM (ρ : (c : {c : Fin (r+1) // c ≠ z}) → Equiv.Perm (Fin (m c.1))) (k : Fin p) : e (rhM z m e ρ k) = ⟨(e k).1, ρ (e k).1 (e k).2⟩ := by
  simp [rhM, Equiv.sigmaCongrRight]

/-- 同词的单射标号恰为保色置换。 -/
lemma fibM (y : Fin p → X) (hy : Function.Injective y) (F : (Fin p → X) → ℝ) :
    ∑ y' ∈ Finset.univ.filter (fun y' : Fin p → X => Function.Injective y' ∧ wdM z m e y' = wdM z m e y), F y' = ∑ ρ, F (y ∘ rhM z m e ρ) := by
  classical
  symm
  refine Finset.sum_bij (fun ρ _ => y ∘ rhM z m e ρ) ?_ ?_ ?_ fun _ _ => rfl
  · intro ρ _
    have hi : Function.Injective (y ∘ rhM z m e ρ) := hy.comp (rhM z m e ρ).injective
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ?_⟩
    funext x
    by_cases h : ∃ k, y k = x
    · obtain ⟨k, rfl⟩ := h
      have h1 := wd_appM z m e _ hi ((rhM z m e ρ).symm k)
      simp only [Function.comp, Equiv.apply_symm_apply] at h1
      have h2 := rh_appM z m e ρ ((rhM z m e ρ).symm k)
      rw [Equiv.apply_symm_apply] at h2
      rw [wd_appM z m e y hy k, h2]; exact h1
    · rw [wd_outM z m e y x h, wd_outM]
      rintro ⟨k, hk⟩; exact h ⟨_, hk⟩
  · intro ρ _ ρ' _ h
    funext c; ext i
    have h1 := hy (congrFun h (e.symm ⟨c, i⟩))
    have h2 := congrArg e h1
    rw [rh_appM, rh_appM, Equiv.apply_symm_apply] at h2
    exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
  · intro y' hy'
    obtain ⟨-, hi, hw⟩ := Finset.mem_filter.mp hy'
    have hex : ∀ k, ∃ k', y k' = y' k ∧ (e k').1 = (e k).1 := by
      intro k
      have h1 := congrFun hw (y' k)
      rw [wd_appM z m e y' hi] at h1
      by_cases h : ∃ k', y k' = y' k
      · obtain ⟨k', hk'⟩ := h
        rw [← hk', wd_appM z m e y hy] at h1
        exact ⟨k', hk', (Subtype.ext h1).symm⟩
      · rw [wd_outM z m e y _ h] at h1
        exact absurd h1 (e k).1.2
    choose g hg1 hg2 using hex
    have hgi : Function.Injective g := fun a b h => hi (by rw [← hg1, ← hg1, h])
    have hq : ∀ c (i : Fin (m c.1)), ∃ i', e (g (e.symm ⟨c, i⟩)) = ⟨c, i'⟩ := by
      intro c i
      have h := hg2 (e.symm ⟨c, i⟩)
      rw [Equiv.apply_symm_apply] at h
      generalize e (g (e.symm ⟨c, i⟩)) = q at h ⊢
      obtain ⟨c', i'⟩ := q
      change c' = c at h
      subst h
      exact ⟨i', rfl⟩
    choose u hu using hq
    have hρ : ∀ c, Function.Injective (u c) := by
      intro c i j h
      have h1 : e (g (e.symm ⟨c, i⟩)) = e (g (e.symm ⟨c, j⟩)) := by rw [hu, hu, h]
      have h2 := e.symm.injective (hgi (e.injective h1))
      exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
    refine ⟨fun c => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hρ c)), Finset.mem_univ _, ?_⟩
    funext k
    rw [← hg1 k]
    refine congrArg y (e.injective ?_)
    rw [rh_appM]
    have h := hu (e k).1 (e k).2
    rw [show (⟨(e k).1, (e k).2⟩ : (c : {c : Fin (r+1) // c ≠ z}) × Fin (m c.1)) = e k from rfl, Equiv.symm_apply_apply] at h
    exact h.symm

variable {ι : Type} [DecidableEq ι] [Subsingleton ι] (b : X → ι) (B : ι)

lemma wd_cntM (y : Fin p → X) (hy : Function.Injective y) : cnt b (wdM z m e y) = fun _ => nM z (Fintype.card X) m := by
  funext B'
  refine nM_uni z _ m _ (tot_eq b _ B') fun c hc => ?_
  unfold cnt
  have : (Finset.univ.filter fun x => b x = B' ∧ wdM z m e y x = c) = Finset.univ.image fun i : Fin (m c) => y (e.symm ⟨⟨c, hc⟩, i⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨-, h⟩
      by_cases hx : ∃ k, y k = x
      · obtain ⟨k, rfl⟩ := hx
        rw [wd_appM z m e y hy] at h
        have h' : (e k).1 = ⟨c, hc⟩ := Subtype.ext h
        have h2 : ∃ i : Fin (m c), e k = ⟨⟨c, hc⟩, i⟩ := by
          generalize e k = q at h' ⊢
          obtain ⟨c', i'⟩ := q
          change c' = _ at h'
          subst h'
          exact ⟨i', rfl⟩
        obtain ⟨i, hi⟩ := h2
        exact ⟨i, congrArg y (by rw [← hi, Equiv.symm_apply_apply])⟩
      · rw [wd_outM z m e y x hx] at h; exact absurd h.symm hc
    · rintro ⟨i, rfl⟩
      refine ⟨Subsingleton.elim _ _, ?_⟩
      rw [wd_appM z m e y hy, Equiv.apply_symm_apply]
  rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (e.symm.injective (hy h))).2

include B in
lemma wd_exM (w : Wd X r) (hw : cnt b w = fun _ => nM z (Fintype.card X) m) : ∃ y : Fin p → X, Function.Injective y ∧ wdM z m e y = w := by
  classical
  have hc : ∀ c : {c : Fin (r+1) // c ≠ z}, Nonempty (Fin (m c.1) ≃ {x // w x = c.1}) := by
    intro c
    refine Fintype.card_eq.mp ?_
    have h := congrFun (congrFun hw B) c.1
    simp only [nM, c.2, ite_false] at h
    rw [Fintype.card_fin, Fintype.card_subtype, ← h]
    unfold cnt
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩
  let E := fun c => Classical.choice (hc c)
  have hy : Function.Injective fun k => (E (e k).1 (e k).2 : X) := by
    intro k k' h
    change (E (e k).1 (e k).2 : X) = E (e k').1 (e k').2 at h
    have h1 := (E (e k).1 (e k).2).2
    have h2 := (E (e k').1 (e k').2).2
    rw [h, h2] at h1
    have h3 : (e k).1 = (e k').1 := Subtype.ext h1.symm
    apply e.injective
    clear h1 h2
    generalize e k = q at h h3 ⊢
    generalize e k' = q' at h h3 ⊢
    obtain ⟨c, i⟩ := q
    obtain ⟨c', i'⟩ := q'
    change c = c' at h3
    subst h3
    exact congrArg (Sigma.mk c) ((E c).injective (Subtype.ext h))
  refine ⟨_, hy, ?_⟩
  funext x
  by_cases h : ∃ k, (E (e k).1 (e k).2 : X) = x
  · obtain ⟨k, rfl⟩ := h
    rw [wd_appM z m e _ hy k]
    exact (E (e k).1 (e k).2).2.symm
  · rw [wd_outM z m e _ x h]
    by_contra hx
    refine h ⟨e.symm ⟨⟨w x, Ne.symm hx⟩, (E ⟨w x, Ne.symm hx⟩).symm ⟨x, rfl⟩⟩, ?_⟩
    have h1 : ∀ q, (E (e (e.symm q)).1 (e (e.symm q)).2 : X) = E q.1 q.2 := fun q => by rw [Equiv.apply_symm_apply]
    exact (h1 _).trans (by simp)

variable {I : Type} [Fintype I] (τ : I → Equiv.Perm X) (hτ : ∀ i, ∃ a b, τ i = Equiv.swap a b)

include B hτ in
/-- 截断扇区迹的标号展开。 -/
theorem labelM (t : ℝ) : (∏ c : {c : Fin (r+1) // c ≠ z}, ((m c.1).factorial:ℝ)) * trace (Sn b (fun _ => nM z (Fintype.card X) m) * hk (GW r τ) t) =
    ∑ ρ, ∑ y ∈ Finset.univ.filter (fun y : Fin p → X => Function.Injective y), hk (GA p τ) t y (y ∘ rhM z m e ρ) := by
  classical
  have h1 : ∀ y ∈ Finset.univ.filter (fun y : Fin p → X => Function.Injective y),
      ∑ ρ, hk (GA p τ) t y (y ∘ rhM z m e ρ) = hk (GW r τ) t (wdM z m e y) (wdM z m e y) := by
    intro y hy
    have hy := (Finset.mem_filter.mp hy).2
    rw [← fibM z m e y hy fun y' => hk (GA p τ) t y y']
    have h := lump (st (p := p) τ) (fun i (w : Wd X r) => w ∘ τ i) (wdM z m e) (fun f y => Finset.sum_congr rfl fun i _ => by
      obtain ⟨a, c, hac⟩ := hτ i
      exact congrArg f (wd_swapM z m e y (τ i) (by intro x; rw [hac]; simp))) t y (wdM z m e y)
    refine Eq.trans ?_ h
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y' _ => ?_
    by_cases hi : Function.Injective y'
    · simp only [hi, true_and]; rfl
    · rw [ite_eq_right fun h => hi h.1]
      have : hk (gen (st (p := p) τ)) t y y' = 0 := hk_block (GA p τ) Function.Injective (GA_block τ) t y y' hy hi
      rw [this]; simp
  rw [Finset.sum_comm, Finset.sum_congr rfl h1]
  unfold Sn
  rw [Pc_trace, ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter fun w : Wd X r => cnt b w = fun _ => nM z (Fintype.card X) m) (g := wdM z m e)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, wd_cntM z m e b y (Finset.mem_filter.mp hy).2⟩), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨y0, hy0, hyw⟩ := wd_exM z m e b B w (Finset.mem_filter.mp hw).2
  rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.filter_filter]
  have h2 := fibM z m e y0 hy0 fun _ => hk (GW r τ) t w w
  rw [hyw] at h2
  rw [h2, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [Finset.card_univ, Fintype.card_pi]
  simp [Fintype.card_perm]

/-- 独立粒子的扭曲迹按颜色分解。 -/
lemma facBM (t : ℝ) : ∑ ρ, ∑ y : Fin p → X, hk (GB p τ) t y (y ∘ rhM z m e ρ) =
    ∏ c : {c : Fin (r+1) // c ≠ z}, ∑ ρ : Equiv.Perm (Fin (m c.1)), ∑ y : Fin (m c.1) → X, hk (GB (m c.1) τ) t y (y ∘ ρ) := by
  classical
  let Λ := {c : Fin (r+1) // c ≠ z}
  let E : ((c : Λ) → Fin (m c.1) → X) ≃ (Fin p → X) := (Equiv.piCurry (fun (c : Λ) (_ : Fin (m c.1)) => X)).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl X))
  have hE : ∀ Y k, E Y k = Y (e k).1 (e k).2 := fun Y k => rfl
  have h1 : ∀ ρ, ∑ y : Fin p → X, hk (GB p τ) t y (y ∘ rhM z m e ρ) = ∑ Y : (c : Λ) → Fin (m c.1) → X, ∏ c, hk (GB (m c.1) τ) t (Y c) (Y c ∘ ρ c) := by
    intro ρ
    rw [← Equiv.sum_comp E]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hk1 : ∀ k, E Y (rhM z m e ρ k) = Y (e k).1 (ρ (e k).1 (e k).2) := fun k =>
      congrArg (fun q : (c : Λ) × Fin (m c.1) => Y q.1 q.2) (rh_appM z m e ρ k)
    simp only [PB_eq, Function.comp, hk1, hE]
    rw [← Fintype.prod_sigma' fun (c : Λ) (i : Fin (m c.1)) => hk (G1 τ) t (Y c i) (Y c (ρ c i))]
    exact Equiv.prod_comp e fun q => hk (G1 τ) t (Y q.1 q.2) (Y q.1 (ρ q.1 q.2))
  rw [Finset.sum_congr rfl fun ρ _ => h1 ρ]
  have h2 : ∀ ρ : (c : Λ) → Equiv.Perm (Fin (m c.1)), ∑ Y : (c : Λ) → Fin (m c.1) → X, ∏ c, hk (GB (m c.1) τ) t (Y c) (Y c ∘ ρ c) = ∏ c, ∑ y : Fin (m c.1) → X, hk (GB (m c.1) τ) t y (y ∘ ρ c) := by
    intro ρ
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.sum_congr rfl fun ρ _ => h2 ρ, Finset.prod_univ_sum, Fintype.piFinset_univ]

end lab

section lim

lemma rhob0 (L : ℕ) [NeZero L] (hL : 3 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (p : ℕ) (ρ : Equiv.Perm (Fin p)) :
    |∑ y ∈ Finset.univ.filter (fun y : Fin p → FSM.Tor L => Function.Injective y), hk (GA p (FSM.tau L)) β y (y ∘ ρ) -
        ∑ y : Fin p → FSM.Tor L, hk (GB p (FSM.tau L)) β y (y ∘ ρ)| ≤ Er L β p := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    have a1 : ∀ (G : Matrix (Fin 0 → FSM.Tor L) (Fin 0 → FSM.Tor L) ℝ), (∀ x, ∑ y, G x y = 0) → ∀ x y, hk G β x y = 1 := by
      intro G hG x y
      have h := hk_row G hG β x
      rw [Fintype.sum_eq_single y fun v hv => absurd (Subsingleton.elim v y) hv] at h
      exact h
    have a2 : (Finset.univ.filter fun y : Fin 0 → FSM.Tor L => Function.Injective y) = Finset.univ :=
      Finset.filter_true_of_mem fun y _ => Function.injective_of_subsingleton y
    rw [a2, Finset.sum_congr rfl fun y _ => a1 (GA 0 (FSM.tau L)) (gen_row _) y (y ∘ ρ), Finset.sum_congr rfl fun y _ => a1 (GB 0 (FSM.tau L)) (gen_row _) y (y ∘ ρ), sub_self, abs_zero]
    unfold Er; simp
  · exact rhob L hL hβ h ρ

/-- 独立粒子对称化迹。 -/
noncomputable def Ds (L : ℕ) [NeZero L] (β : ℝ) (J : ℕ) : ℝ :=
  (1/(J.factorial:ℝ)) * ∑ ρ : Equiv.Perm (Fin J), ∑ y : Fin J → FSM.Tor L, hk (GB J (FSM.tau L)) β y (y ∘ ρ)

variable (β : ℕ → ℝ) (t : ℝ) (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l/((l:ℝ)+3)^2) atTop (𝓝 t)) (c : ℕ → ℝ)
    (hc : ∀ k, Tendsto (fun l => Fb (l+3) (β l) k) atTop (𝓝 (c k)))

include hβ ht hlim hc in
lemma Ds_lim (J : ℕ) : Tendsto (fun l => Ds (l+3) (β l) J) atTop (𝓝 (c J)) := by
  have hF : (0:ℝ) < J.factorial := by positivity
  have h1 : Tendsto (fun l => Fb (l+3) (β l) J - Ds (l+3) (β l) J) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun l => ?_) (Er_lim β t ht hlim J)
    rw [Fb_eq, Ds, ← mul_sub, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hF]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ _ fun ρ _ =>
      rhob0 (l+3) (by omega) (hβ l).le J ρ).trans (le_of_eq ?_))
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have h2 := (hc J).sub h1
  rw [sub_zero] at h2
  exact h2.congr fun l => by ring

include hβ ht hlim hc in
/-- 逐色截断扇区迹的极限。 -/
theorem truncM (r : ℕ) (m : Fin (r+1) → ℕ) (z : Fin (r+1)) :
    Tendsto (fun l => FF r (l+3) (fun _ => nM z ((l+3)^3) m) (β l)) atTop (𝓝 (∏ d ∈ Finset.univ.erase z, c (m d))) := by
  let p := Fintype.card ((c : {c : Fin (r+1) // c ≠ z}) × Fin (m c.1))
  let e : Fin p ≃ (c : {c : Fin (r+1) // c ≠ z}) × Fin (m c.1) := (Fintype.equivFin _).symm
  have hE := Er_lim β t ht hlim p
  have hsub : ∀ g : ℕ → ℝ, ∏ d ∈ Finset.univ.erase z, g (m d) = ∏ d : {c : Fin (r+1) // c ≠ z}, g (m d.1) := fun g => by
    refine (Finset.prod_subtype _ (fun x => ?_) fun d => g (m d))
    simp
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ∏ c : {c : Fin (r+1) // c ≠ z}, ((m c.1).factorial:ℝ) := ⟨_, rfl⟩
  have hFp : 0 < F := by rw [hF]; exact Finset.prod_pos fun _ _ => by positivity
  have hP : Tendsto (fun l => ∏ d : {c : Fin (r+1) // c ≠ z}, Ds (l+3) (β l) (m d.1)) atTop (𝓝 (∏ d ∈ Finset.univ.erase z, c (m d))) := by
    rw [hsub]
    exact tendsto_finsetProd _ fun d _ => Ds_lim β t hβ ht hlim c hc _
  have h3 : Tendsto (fun l => FF r (l+3) (fun _ => nM z ((l+3)^3) m) (β l) - ∏ d : {c : Fin (r+1) // c ≠ z}, Ds (l+3) (β l) (m d.1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun l => ?_) hE
    have h4 := labelM (X := FSM.Tor (l+3)) z m e (bi (l+3) 1) default (FSM.tau (l+3)) (tau_swap _) (β l)
    have h5 := facBM (X := FSM.Tor (l+3)) z m e (FSM.tau (l+3)) (β l)
    rw [cardT, ← hF] at h4
    have h6 : F * (FF r (l+3) (fun _ => nM z ((l+3)^3) m) (β l) - ∏ d : {c : Fin (r+1) // c ≠ z}, Ds (l+3) (β l) (m d.1)) =
        ∑ ρ, (∑ y ∈ Finset.univ.filter (fun y : Fin p → FSM.Tor (l+3) => Function.Injective y), hk (GA p (FSM.tau (l+3))) (β l) y (y ∘ rhM z m e ρ) -
          ∑ y : Fin p → FSM.Tor (l+3), hk (GB p (FSM.tau (l+3))) (β l) y (y ∘ rhM z m e ρ)) := by
      rw [Finset.sum_sub_distrib, ← h4, h5, mul_sub]
      unfold FF
      congr 1
      rw [hF, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ => ?_
      unfold Ds
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    have h7 : |F * (FF r (l+3) (fun _ => nM z ((l+3)^3) m) (β l) - ∏ d : {c : Fin (r+1) // c ≠ z}, Ds (l+3) (β l) (m d.1))| ≤ F * Er (l+3) (β l) p := by
      rw [h6]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ _ fun ρ _ =>
        rhob0 (l+3) (by omega) (hβ l).le p (rhM z m e ρ)).trans (le_of_eq ?_))
      rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_pi, hF]
      simp [Fintype.card_perm]
    rw [abs_mul, abs_of_pos hFp] at h7
    exact le_of_mul_le_mul_left h7 hFp
  have h8 := h3.add hP
  rw [zero_add] at h8
  exact h8.congr fun l => by ring

end lim
end FCT
end

section
namespace FCT
open Matrix FDD FME Filter Topology

lemma cardS {r s : ℕ} (M : Finset (Fin (r+1))) (hM : M.card = s+1) (V : ℕ) : (Finset.piAntidiag M V).card = (V+s).choose s := by
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := M) V
  rw [hM, show s+1+V-1 = V+s by omega] at h
  rw [← Nat.choose_symm_add, ← h]
  symm
  refine Finset.card_bij (fun f _ => (f : Fin (r+1) → ℕ)) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_finsuppAntidiag] at hf
    exact Finset.mem_piAntidiag.mpr ⟨hf.1, fun i hi => hf.2 (Finsupp.mem_support_iff.mpr hi)⟩
  · intro f _ g _ h; exact DFunLike.coe_injective h
  · intro n hn
    refine ⟨Finsupp.equivFunOnFinite.symm n, ?_, rfl⟩
    simp only [Finset.mem_finsuppAntidiag]
    exact ⟨(Finset.mem_piAntidiag.mp hn).1, fun i hi => (Finset.mem_piAntidiag.mp hn).2 i (Finsupp.mem_support_iff.mp hi)⟩

/-- 少数颜色计数固定的扇区。 -/
def NN {r : ℕ} (M : Finset (Fin (r+1))) (lam : Fin (r+1) → ℕ) (V : ℕ) : Finset (Fin (r+1) → ℕ) :=
  (Finset.piAntidiag Finset.univ V).filter fun n => ∀ d, d ∉ M → n d = lam d

lemma spl {r : ℕ} (M : Finset (Fin (r+1))) (f : Fin (r+1) → ℕ) : ∑ d, f d = ∑ d ∈ M, f d + ∑ d ∈ Mᶜ, f d := (Finset.sum_add_sum_compl M f).symm

lemma NN_le {r s : ℕ} (M : Finset (Fin (r+1))) (hM : M.card = s+1) (lam : Fin (r+1) → ℕ) (V : ℕ) :
    (NN M lam V).card ≤ (V+s).choose s := by
  have h1 : (NN M lam V).card ≤ (Finset.piAntidiag M (V - ∑ d ∈ Mᶜ, lam d)).card := by
    refine Finset.card_le_card_of_injOn (fun n d => if d ∈ M then n d else 0) ?_ ?_
    · intro n hn
      obtain ⟨a1, a2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have a3 := (Finset.mem_piAntidiag.mp a1).1
      rw [spl M, Finset.sum_congr rfl fun d hd => a2 d (Finset.mem_compl.mp hd)] at a3
      refine Finset.mem_coe.mpr (Finset.mem_piAntidiag.mpr ⟨?_, fun i hi => ?_⟩)
      · rw [Finset.sum_congr rfl fun d hd => ite_eq_left hd]
        exact Nat.eq_sub_of_add_eq a3
      · by_contra h; exact hi (ite_eq_right h)
    · intro n hn n' hn' h
      have a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      have a3 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn')).2
      funext d
      by_cases hd : d ∈ M
      · have := congrFun h d
        simpa [hd] using this
      · rw [a2 d hd, a3 d hd]
  rw [cardS M hM] at h1
  exact h1.trans (Nat.choose_le_choose s (by omega))

lemma NN_ge {r s : ℕ} (M : Finset (Fin (r+1))) (hM : M.card = s+1) (lam : Fin (r+1) → ℕ) (V J : ℕ) (h : ∑ d ∈ Mᶜ, lam d + (s+1)*J ≤ V) :
    (V - (∑ d ∈ Mᶜ, lam d + (s+1)*J) + s).choose s ≤ ((NN M lam V).filter fun n => ∀ d ∈ M, J ≤ n d).card := by
  rw [← cardS M hM]
  refine Finset.card_le_card_of_injOn (fun n d => if d ∈ M then n d + J else lam d) ?_ ?_
  · intro n hn
    have hn := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hn)).1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun i _ => Finset.mem_univ i⟩, fun d hd => ite_eq_right hd⟩, fun d hd => ?_⟩)
    · rw [spl M, Finset.sum_congr rfl fun d hd => ite_eq_left hd, Finset.sum_congr rfl fun d hd => ite_eq_right (Finset.mem_compl.mp hd),
        Finset.sum_add_distrib, Finset.sum_const, hM, smul_eq_mul]
      have h1 : ∑ d ∈ M, n d = V - (∑ d ∈ Mᶜ, lam d + (s+1)*J) := hn
      rw [h1]
      exact (by intro A B V h; omega : ∀ A B V : ℕ, A+B ≤ V → V-(A+B)+B+A = V) _ _ _ h
    · change J ≤ if d ∈ M then n d + J else lam d
      rw [ite_eq_left hd]; exact Nat.le_add_left _ _
  · intro n hn n' hn' h
    have a2 := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hn)).2
    have a3 := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hn')).2
    funext d
    by_cases hd : d ∈ M
    · have := congrFun h d
      simpa [hd] using this
    · have b1 : n d = 0 := by by_contra h; exact hd (a2 d h)
      have b2 : n' d = 0 := by by_contra h; exact hd (a3 d h)
      rw [b1, b2]

lemma FF_nn (r L : ℕ) [NeZero L] (n : Fin (r+1) → ℕ) (β : ℝ) : 0 ≤ FF r L (fun _ => n) β :=
  tr_nonneg _ (GW_tr _ tau_sw) _ (Pc_tr _) (Pc_sq _) _

section lim2
variable (β : ℕ → ℝ) (t : ℝ) (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l/((l:ℝ)+3)^2) atTop (𝓝 t)) (c : ℕ → ℝ)
    (hc : ∀ k, Tendsto (fun l => Fb (l+3) (β l) k) atTop (𝓝 (c k)))

include hβ ht hlim hc in
/-- 对全部扇区一致的截断估计。 -/
theorem keyM (r : ℕ) : ∃ C g : ℝ, 0 ≤ C ∧ 0 < g ∧ (∀ᶠ l : ℕ in atTop, ∀ n : Fin (r+1) → ℕ, FF r (l+3) (fun _ => n) (β l) ≤ C) ∧
    ∀ J, 1 ≤ J → ∀ ε > 0, ∀ᶠ l in atTop, ∀ n : Fin (r+1) → ℕ, ∑ d, n d = (l+3)^3 → ∀ z, (∀ d, n d ≤ n z) →
      |FF r (l+3) (fun _ => n) (β l) - ∏ d ∈ Finset.univ.erase z, c (min J (n d))| ≤ C * Real.exp (-g*J) + ε := by
  obtain ⟨C, L0, hC0, hC⟩ := ubound r (show 0 < t/4 by positivity)
  have hev : ∀ᶠ l : ℕ in atTop, L0 ≤ l+3 ∧ t/2*((l+3:ℕ):ℝ)^2 ≤ β l := by
    filter_upwards [hlim.eventually (lt_mem_nhds (show t/2 < t by linarith)), eventually_ge_atTop L0] with l h1 h2
    refine ⟨by omega, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at h1
    push_cast; exact h1.le
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (t/2)/(72*(r+1)) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  have hub : ∀ᶠ l : ℕ in atTop, ∀ n : Fin (r+1) → ℕ, FF r (l+3) (fun _ => n) (β l) ≤ C ∧ FF r (l+3) (fun _ => n) (β l/2) ≤ C := by
    filter_upwards [hev] with l hl n
    obtain ⟨z, hz⟩ := Finite.exists_max n
    have : 0 ≤ t*((l+3:ℕ):ℝ)^2 := by positivity
    exact ⟨hC (l+3) hl.1 (β l) (by linarith [hl.2]) _ (fun _ => z) fun _ d => hz d, hC (l+3) hl.1 (β l/2) (by linarith [hl.2]) _ (fun _ => z) fun _ d => hz d⟩
  refine ⟨C, g, hC0, hg0, hub.mono fun l h n => (h n).1, ?_⟩
  intro J hJ ε hε
  have h1 : ∀ᶠ l in atTop, ∀ z : Fin (r+1), ∀ m : Fin (r+1) → Fin (J+1), |FF r (l+3) (fun _ => nM z ((l+3)^3) fun d => (m d:ℕ)) (β l) - ∏ d ∈ Finset.univ.erase z, c (m d)| < ε :=
    eventually_all.mpr fun z => eventually_all.mpr fun m => (Metric.tendsto_nhds.mp (truncM β t hβ ht hlim c hc r (fun d => (m d:ℕ)) z)) ε hε
  filter_upwards [h1, hub, hev] with l a1 a2 a3 n hn z hz
  have hn : ∑ d, n d = Fintype.card (Xt (l+3)) := by rw [cardT]; exact hn
  have b1 := lowM (r := r) (bi (l+3) 1) z (FSM.tau (l+3)) tau_sw default (fun c => min J (n c)) n hz hn (fun c => min_le_right _ _) (β l)
  have hLp : (0:ℝ) < ((l+3:ℕ):ℝ) := by positivity
  have hcmp : ∀ x : Wd (Xt (l+3)) r → ℝ, x ⬝ᵥ (((1/2:ℝ) • GW r (FSM.tau (l+3)) + (1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)) • KW r (bi (l+3) 1)) *ᵥ x) ≤
      x ⬝ᵥ (GW r (FSM.tau (l+3)) *ᵥ x) := by
    intro x
    have h1 := cmpK (l+3) 1 x (ℓ := ((l+3:ℕ):ℝ)) (v := ((l+3:ℕ):ℝ)^3) (fun c => by
        have := Finset.card_le_univ (Ln (l+3) 1 c)
        rw [ZMod.card] at this; exact_mod_cast this) (fun B => by
        have := Finset.card_le_univ (Bk (l+3) 1 B)
        rw [cardT] at this; exact_mod_cast this)
    have h0 : x ⬝ᵥ (GW r (be (l+3) 1) *ᵥ x) ≤ x ⬝ᵥ (GW r (FSM.tau (l+3)) *ᵥ x) := by
      rw [GW_quad _ (be_sw (l+3) 1), GW_quad _ tau_sw]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => Ee_be_le (l+3) 1 x e) (by norm_num)
    rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h2 := h1.trans (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 36*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3))
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3))
    have h4 : 1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3) * (36*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3 * (x ⬝ᵥ (GW r (FSM.tau (l+3)) *ᵥ x))) =
        1/2 * (x ⬝ᵥ (GW r (FSM.tau (l+3)) *ᵥ x)) := by
      field_simp; ring
    rw [h4] at h3; linarith
  have b2 := upM (r := r) (bi (l+3) 1) z (FSM.tau (l+3)) tau_sw default n hz hn (by rw [cardT]; positivity) (Nat.lt_of_lt_of_le Nat.zero_lt_one hJ)
    (η := 1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)) (by positivity) hcmp (hβ l).le
  rw [cardT] at b1 b2
  have a4 := abs_lt.mp (a1 z fun d => ⟨min J (n d), Nat.lt_succ_of_le (min_le_left _ _)⟩)
  have b3 : Real.exp (-(1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)*β l*((((l+3)^3:ℕ):ℝ)/(r+1)))*J) ≤ Real.exp (-g*J) := by
    refine Real.exp_le_exp.mpr ?_
    have h3 : g ≤ 1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)*β l*((((l+3)^3:ℕ):ℝ)/(r+1)) := by
      have h4 : g = 1/(72*((l+3:ℕ):ℝ)^2*((l+3:ℕ):ℝ)^3)*(t/2*((l+3:ℕ):ℝ)^2)*((((l+3)^3:ℕ):ℝ)/(r+1)) := by
        rw [hg]; push_cast; field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3.2 (by positivity)) (by positivity)
    have := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) J)
    linarith
  have b4 := mul_le_mul b3 (a2 n).2 (FF_nn _ _ _ _) (Real.exp_pos _).le
  have b5 : 0 ≤ C * Real.exp (-g*J) := mul_nonneg hC0 (Real.exp_pos _).le
  unfold FF at a4 b4 ⊢
  rw [abs_le]
  constructor <;> linarith [a4.1, a4.2]

lemma V_top : Tendsto (fun l : ℕ => (l+3)^3) atTop atTop :=
  tendsto_atTop_mono (fun l => (by nlinarith [Nat.zero_le l, sq_nonneg (l:ℤ), Nat.zero_le (l^2), Nat.zero_le (l^3)] : l ≤ (l+3)^3)) tendsto_id

lemma gl {g : ℝ} (hg0 : 0 < g) (C : ℝ) : Tendsto (fun J : ℕ => C * Real.exp (-g*J)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun J : ℕ => Real.exp (-g*J)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hg0)
  simpa using h1.const_mul C

include hβ ht hlim hc in
/-- 单种固定粒子数权重的极限。 -/
theorem c_lim (hc2 : ∀ z, 0 < z → z < 1 → HasSum (fun k => c k * z^k) (Real.exp (SS t z))) : Tendsto c atTop (𝓝 (Real.exp (S0 t 1))) := by
  obtain ⟨C, g, hC0, hg0, -, key⟩ := keyM β t hβ ht hlim c hc 1
  have key2 : ∀ J, 1 ≤ J → ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ n : Fin 2 → ℕ, ∑ d, n d = (l+3)^3 → (∀ d, J ≤ n d) → |FF 1 (l+3) (fun _ => n) (β l) - c J| ≤ C * Real.exp (-g*J) + ε := by
    intro J hJ ε hε
    filter_upwards [key J hJ ε hε] with l h n hn hn2
    obtain ⟨z, hz⟩ := Finite.exists_max n
    have := h n hn z hz
    rw [Finset.prod_congr rfl fun d _ => by rw [min_eq_left (hn2 d)], Finset.prod_const] at this
    simpa using this
  have hcau : CauchySeq fun J => c (J+1) := by
    refine cauchySeq_of_le_tendsto_0 (fun J : ℕ => 2*(C * Real.exp (-g*((J+1:ℕ):ℝ)))) ?_ ?_
    · intro I J N hI hJ
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((V_top.eventually_ge_atTop (2*(max (I+1) (J+1)))).and (key2 (I+1) (by omega) (ε/2) (by positivity))).and (key2 (J+1) (by omega) (ε/2) (by positivity))).exists
      obtain ⟨P, hP⟩ : ∃ P, P = max (I+1) (J+1) := ⟨_, rfl⟩
      rw [← hP] at a0
      have h1 : I+1 ≤ P := by rw [hP]; exact le_max_left _ _
      have h2 : J+1 ≤ P := by rw [hP]; exact le_max_right _ _
      let n : Fin 2 → ℕ := ![P, (l+3)^3 - P]
      have hn : ∑ d, n d = (l+3)^3 := by simp only [Fin.sum_univ_two, n, cons_val_zero, cons_val_one]; omega
      have hn1 : ∀ d, P ≤ n d := by
        intro d; fin_cases d
        · exact le_rfl
        · change P ≤ (l+3)^3 - P; omega
      have b1 := a1 n hn fun d => h1.trans (hn1 d)
      have b2 := a2 n hn fun d => h2.trans (hn1 d)
      have m : ∀ K : ℕ, N ≤ K → C * Real.exp (-g*((K+1:ℕ):ℝ)) ≤ C * Real.exp (-g*((N+1:ℕ):ℝ)) := by
        intro K hK
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
        have : ((N+1:ℕ):ℝ) ≤ ((K+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hK
        nlinarith
      have m1 := m I hI
      have m2 := m J hJ
      rw [Real.dist_eq]
      have h1 := abs_sub_le (c (I+1)) (FF 1 (l+3) (fun _ => n) (β l)) (c (J+1))
      rw [abs_sub_comm (c (I+1)) (FF 1 (l+3) (fun _ => n) (β l))] at h1
      change _ ≤ 2*(C * Real.exp (-g*((N+1:ℕ):ℝ))) + ε
      linarith
    · have := ((tendsto_add_atTop_iff_nat 1).mpr (gl hg0 C)).const_mul 2
      rwa [mul_zero] at this
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete hcau
  have hc' := (tendsto_add_atTop_iff_nat (f := c) 1).mp hK
  rwa [← abel c ht hc2 hc']

include hβ ht hlim hc in
/-- 固定少数颜色计数后的扇区平均。 -/
theorem avgM (hc2 : ∀ z, 0 < z → z < 1 → HasSum (fun k => c k * z^k) (Real.exp (SS t z))) {r s : ℕ} (M : Finset (Fin (r+1))) (hM : M.card = s+1) (lam : Fin (r+1) → ℕ) :
    Tendsto (fun l => (∑ n ∈ NN M lam ((l+3)^3), FF r (l+3) (fun _ => n) (β l))/(((l+3)^3+s).choose s:ℝ)) atTop
      (𝓝 (Real.exp (S0 t 1)^s * ∏ d ∈ Mᶜ, c (lam d))) := by
  obtain ⟨C, g, hC0, hg0, hub, key⟩ := keyM β t hβ ht hlim c hc r
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (S0 t 1)^s * ∏ d ∈ Mᶜ, c (lam d) := ⟨_, rfl⟩
  rw [← hK]
  have hKl : Tendsto (fun J => c J^s * ∏ d ∈ Mᶜ, c (lam d)) atTop (𝓝 K) := by
    rw [hK]; exact ((c_lim β t hβ ht hlim c hc hc2).pow s).mul_const _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨J, ⟨b1, b2⟩, hJ1⟩ := ((((gl hg0 C).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).and ((Metric.tendsto_nhds.mp hKl) (ε/4) (by positivity))).and
    (eventually_ge_atTop (1 + ∑ d, lam d))).exists
  have hJl : ∀ d, lam d < J := fun d => by
    have := Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_univ d); omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ d ∈ Mᶜ, lam d + (s+1)*J := ⟨_, rfl⟩
  have hrat : Tendsto (fun l : ℕ => (C+2*|K|) * (1 - ((((l+3)^3+s) - Q).choose s:ℝ)/(((l+3)^3+s).choose s:ℝ))) atTop (𝓝 0) := by
    have h1 := (choose_ratio s Q).comp (tendsto_atTop_mono (fun l => Nat.le_add_right ((l+3)^3) s) V_top)
    have h2 := (h1.const_sub 1).const_mul (C+2*|K|)
    rw [sub_self, mul_zero] at h2
    exact h2
  filter_upwards [key J (by omega) (ε/4) (by positivity), hub, hrat.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)), V_top.eventually_ge_atTop Q] with l d1 d2 d3 d4
  have hgc := NN_ge M hM lam ((l+3)^3) J (hQ ▸ d4)
  have hNc := NN_le M hM lam ((l+3)^3)
  rw [← hQ, show (l+3)^3 - Q + s = (l+3)^3 + s - Q by omega] at hgc
  have hNp : (0:ℝ) < (((l+3)^3+s).choose s:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have hterm : ∀ n ∈ NN M lam ((l+3)^3), |FF r (l+3) (fun _ => n) (β l) - K| ≤ 3*(ε/4) + ((C+|K|) - if (∀ d ∈ M, J ≤ n d) then (C+|K|) else 0) := by
    intro n hn
    obtain ⟨n1, n2⟩ := Finset.mem_filter.mp hn
    split_ifs with h
    · obtain ⟨z, hz⟩ := Finite.exists_max n
      have hzM : z ∈ M := by
        by_contra hzM
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
        have e1 := h d hd
        have e2 := hz d
        have e3 := hJl z
        rw [n2 z hzM] at e2; omega
      have e4 := d1 n (Finset.mem_piAntidiag.mp n1).1 z hz
      have e5 : ∏ d ∈ Finset.univ.erase z, c (min J (n d)) = c J^s * ∏ d ∈ Mᶜ, c (lam d) := by
        have e6 : Finset.univ.erase z = M.erase z ∪ Mᶜ := by
          ext d; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_compl]
          constructor
          · rintro ⟨a, -⟩; by_cases hd : d ∈ M
            · exact Or.inl ⟨a, hd⟩
            · exact Or.inr hd
          · rintro (a | a)
            · exact ⟨a.1, trivial⟩
            · exact ⟨fun h => a (h ▸ hzM), trivial⟩
        rw [e6, Finset.prod_union (Finset.disjoint_left.mpr fun d hd hd' => Finset.mem_compl.mp hd' (Finset.mem_of_mem_erase hd))]
        congr 1
        · rw [Finset.prod_congr rfl fun d hd => by rw [min_eq_left (h d (Finset.mem_of_mem_erase hd))], Finset.prod_const, Finset.card_erase_of_mem hzM, hM]
          rfl
        · refine Finset.prod_congr rfl fun d hd => ?_
          rw [n2 d (Finset.mem_compl.mp hd), min_eq_right (hJl d).le]
      rw [e5] at e4
      rw [Real.dist_eq] at b2
      have := abs_sub_le (FF r (l+3) (fun _ => n) (β l)) (c J^s * ∏ d ∈ Mᶜ, c (lam d)) K
      linarith
    · have e1 := abs_sub (FF r (l+3) (fun _ => n) (β l)) K
      rw [abs_of_nonneg (FF_nn _ _ _ _)] at e1
      have := d2 n
      linarith
  obtain ⟨S, hS⟩ : ∃ S, S = NN M lam ((l+3)^3) := ⟨_, rfl⟩
  rw [← hS] at hterm hgc hNc ⊢
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (((l+3)^3+s).choose s:ℝ) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = (((l+3)^3+s-Q).choose s:ℝ) := ⟨_, rfl⟩
  have hgc' : N' ≤ ((S.filter fun n => ∀ d ∈ M, J ≤ n d).card:ℝ) := by rw [hN']; exact_mod_cast hgc
  have hgc2 : ((S.filter fun n => ∀ d ∈ M, J ≤ n d).card:ℝ) ≤ S.card := by exact_mod_cast Finset.card_filter_le _ _
  have hNc' : (S.card:ℝ) ≤ N := by rw [hN]; exact_mod_cast hNc
  rw [← hN] at hNp d3 ⊢
  rw [← hN'] at d3
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have e1 : (∑ n ∈ S, FF r (l+3) (fun _ => n) (β l))/N - K = (∑ n ∈ S, (FF r (l+3) (fun _ => n) (β l) - K) - K*(N - S.card))/N := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp; ring
  rw [Real.dist_eq, e1, abs_div, abs_of_pos hNp, div_lt_iff₀ hNp]
  have f1 := abs_sub (∑ n ∈ S, (FF r (l+3) (fun _ => n) (β l) - K)) (K*(N - S.card))
  have f2 := Finset.abs_sum_le_sum_abs (fun n => FF r (l+3) (fun _ => n) (β l) - K) S
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hNc')] at f1
  have e2 := mul_lt_mul_of_pos_right d3 hNp
  have e3 : (C+2*|K|)*(1-N'/N)*N = (C+2*|K|)*(N-N') := by field_simp
  rw [e3] at e2
  have hK0 := abs_nonneg K
  have e4 := mul_le_mul_of_nonneg_right hgc' (show 0 ≤ C+|K| by positivity)
  have e5 := mul_le_mul_of_nonneg_right hNc' (show 0 ≤ C+|K| by positivity)
  have e6 := mul_le_mul_of_nonneg_left (hgc'.trans hgc2) hK0
  have e7 := mul_le_mul_of_nonneg_right hNc' (show 0 ≤ 3*(ε/4) by positivity)
  nlinarith

end lim2
end FCT
end

section
namespace FCT
open Function

section comb
variable {X : Type} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)

/-- 圈长。 -/
noncomputable def ln (x : X) : ℕ := minimalPeriod σ x
noncomputable def orb (x : X) : Finset X := (Finset.range (ln σ x)).image fun i => σ^[i] x

def Ivs (A : Finset X) : Prop := ∀ x, σ x ∈ A ↔ x ∈ A

lemma ln_pos (x : X) : 0 < ln σ x := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts _)

lemma mem_orb (x y : X) : y ∈ orb σ x ↔ ∃ n : ℕ, σ^[n] x = y := by
  constructor
  · intro h; obtain ⟨n, -, h⟩ := Finset.mem_image.mp h; exact ⟨n, h⟩
  · rintro ⟨n, rfl⟩
    exact Finset.mem_image.mpr ⟨n % (ln σ x), Finset.mem_range.mpr (Nat.mod_lt _ (ln_pos σ x)), iterate_mod_minimalPeriod_eq⟩

lemma orb_card (x : X) : (orb σ x).card = ln σ x := by
  unfold orb
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp (Finset.mem_coe.mp hi)) (Finset.mem_range.mp (Finset.mem_coe.mp hj)) h

lemma orb_self (x : X) : x ∈ orb σ x := (mem_orb σ x x).mpr ⟨0, rfl⟩

lemma orb_symm {x y : X} (h : y ∈ orb σ x) : x ∈ orb σ y := by
  obtain ⟨n, rfl⟩ := (mem_orb σ x _).mp h
  refine (mem_orb σ _ _).mpr ⟨ln σ x * n - n, ?_⟩
  have h1 : n ≤ ln σ x * n := Nat.le_mul_of_pos_left _ (ln_pos σ x)
  rw [← iterate_add_apply, Nat.sub_add_cancel h1]
  exact (isPeriodicPt_minimalPeriod σ x).mul_const n

lemma orb_trans {x y w : X} (h : y ∈ orb σ x) (h' : w ∈ orb σ y) : w ∈ orb σ x := by
  obtain ⟨n, rfl⟩ := (mem_orb σ x _).mp h
  obtain ⟨m, rfl⟩ := (mem_orb σ _ _).mp h'
  exact (mem_orb σ _ _).mpr ⟨m+n, iterate_add_apply _ _ _ _⟩

lemma orb_eq {x y : X} (h : y ∈ orb σ x) : orb σ y = orb σ x :=
  Finset.ext fun _ => ⟨fun h' => orb_trans σ h h', fun h' => orb_trans σ (orb_symm σ h) h'⟩

lemma ln_eq {x y : X} (h : y ∈ orb σ x) : ln σ y = ln σ x := by rw [← orb_card, orb_eq σ h, orb_card]

lemma orb_sub {A : Finset X} (hA : Ivs σ A) {x : X} (hx : x ∈ A) : orb σ x ⊆ A := by
  intro y hy
  obtain ⟨n, rfl⟩ := (mem_orb σ x _).mp hy
  clear hy
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact (hA _).mpr ih

lemma orb_iv (x : X) : Ivs σ (orb σ x) := by
  intro y
  constructor
  · intro h; exact orb_trans σ h (orb_symm σ ((mem_orb σ y _).mpr ⟨1, rfl⟩))
  · intro h; exact orb_trans σ h ((mem_orb σ y _).mpr ⟨1, rfl⟩)

variable {σ}
lemma Ivs.sd {A B : Finset X} (hA : Ivs σ A) (hB : Ivs σ B) : Ivs σ (A \ B) := fun x => by
  rw [Finset.mem_sdiff, Finset.mem_sdiff, hA x, hB x]
lemma Ivs.un {A B : Finset X} (hA : Ivs σ A) (hB : Ivs σ B) : Ivs σ (A ∪ B) := fun x => by
  rw [Finset.mem_union, Finset.mem_union, hA x, hB x]
lemma Ivs.univ : Ivs σ Finset.univ := fun x => by simp
variable (σ)

noncomputable def wq (q : ℕ) (A : Finset X) : ℝ := ∏ x ∈ A, (q:ℝ)^((1:ℝ)/ln σ x)

open Classical in
/-- 依次选出给定大小的不变集。 -/
noncomputable def hh (q : ℕ) : List ℕ → Finset X → ℝ
  | [], A => wq σ q A
  | m :: L, A => ∑ S ∈ A.powerset.filter (fun S => Ivs σ S ∧ S.card = m), hh q L (A \ S)

/-- 去掉一个长为 k 的圈。 -/
noncomputable def Mk (k : ℕ) (φ : Finset X → ℝ) (A : Finset X) : ℝ := ∑ x ∈ A.filter (fun x => ln σ x = k), φ (A \ orb σ x)

lemma hh_zero (q : ℕ) (L : List ℕ) (A : Finset X) : hh σ q (0 :: L) A = hh σ q L A := by
  classical
  have : A.powerset.filter (fun S => Ivs σ S ∧ S.card = 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero, Finset.mem_singleton]
    constructor
    · exact fun h => h.2.2
    · rintro rfl; exact ⟨Finset.empty_subset _, fun x => by simp, rfl⟩
  unfold hh
  rw [this, Finset.sum_singleton, Finset.sdiff_empty]
  cases L <;> rfl

/-- 牛顿型恒等式。 -/
theorem newton (q m : ℕ) (L : List ℕ) (A : Finset X) (hA : Ivs σ A) :
    (m:ℝ) * hh σ q (m :: L) A = ∑ i ∈ Finset.range m, Mk σ (i+1) (hh σ q ((m-(i+1)) :: L)) A := by
  classical
  have h1 : (m:ℝ) * hh σ q (m :: L) A = ∑ x ∈ A, ∑ S ∈ (A.powerset.filter (fun S => Ivs σ S ∧ S.card = m)).filter (fun S => x ∈ S), hh σ q L (A \ S) := by
    rw [show hh σ q (m :: L) A = ∑ S ∈ A.powerset.filter (fun S => Ivs σ S ∧ S.card = m), hh σ q L (A \ S) from rfl, Finset.mul_sum]
    simp only [Finset.sum_filter (fun S => _ ∈ S)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨a1, -, a3⟩ := Finset.mem_filter.mp hS
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← a3]; congr 1
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_powerset.mp a1 h, h⟩, fun h => h.2⟩
  have h2 : ∀ x ∈ A, ∑ S ∈ (A.powerset.filter (fun S => Ivs σ S ∧ S.card = m)).filter (fun S => x ∈ S), hh σ q L (A \ S) =
      if ln σ x ≤ m then hh σ q ((m - ln σ x) :: L) (A \ orb σ x) else 0 := by
    intro x hx
    split_ifs with h
    · change _ = ∑ S ∈ (A \ orb σ x).powerset.filter (fun S => Ivs σ S ∧ S.card = m - ln σ x), hh σ q L ((A \ orb σ x) \ S)
      refine Finset.sum_bij' (fun S _ => S \ orb σ x) (fun S _ => orb σ x ∪ S) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨a, a4⟩ := Finset.mem_filter.mp hS
        obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.mp a
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp a1) le_rfl), a2.sd (orb_iv σ x), ?_⟩
        rw [Finset.card_sdiff_of_subset (orb_sub σ a2 a4), a3, orb_card]
      · intro S hS
        obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.mp hS
        have a4 := Finset.mem_powerset.mp a1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset (orb_sub σ hA hx) (a4.trans Finset.sdiff_subset)), (orb_iv σ x).un a2, ?_⟩,
          Finset.mem_union_left _ (orb_self σ x)⟩
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun y hy hy' => (Finset.mem_sdiff.mp (a4 hy')).2 hy), a3, orb_card]
        omega
      · intro S hS
        obtain ⟨a, a4⟩ := Finset.mem_filter.mp hS
        obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.mp a
        exact Finset.union_sdiff_of_subset (orb_sub σ a2 a4)
      · intro S hS
        obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.mp hS
        have a4 := Finset.mem_powerset.mp a1
        exact Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun y hy hy' => (Finset.mem_sdiff.mp (a4 hy')).2 hy)
      · intro S hS
        obtain ⟨a, a4⟩ := Finset.mem_filter.mp hS
        obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.mp a
        congr 1
        rw [sdiff_sdiff_left]
        congr 1
        exact (Finset.union_sdiff_of_subset (orb_sub σ a2 a4)).symm
    · refine Finset.sum_eq_zero fun S hS => ?_
      obtain ⟨a, a4⟩ := Finset.mem_filter.mp hS
      obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.mp a
      have := Finset.card_le_card (orb_sub σ a2 a4)
      rw [orb_card, a3] at this; exact absurd this h
  rw [h1, Finset.sum_congr rfl h2]
  unfold Mk
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hp := ln_pos σ x
  split_ifs with h
  · rw [Finset.sum_eq_single (ln σ x - 1)]
    · rw [Nat.sub_add_cancel hp, ite_eq_left rfl]
    · intro i _ hi; exact ite_eq_right fun h => hi (by omega)
    · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi
  · symm
    refine Finset.sum_eq_zero fun i hi => ite_eq_right fun h' => ?_
    have := Finset.mem_range.mp hi; omega

/-- 内层优先的多次去圈。 -/
noncomputable def Mks : List ℕ → (Finset X → ℝ) → Finset X → ℝ
  | [], φ => φ
  | k :: ρ, φ => Mks ρ (Mk σ k φ)

lemma Mk_congr (k : ℕ) (φ ψ : Finset X → ℝ) (h : ∀ A, Ivs σ A → φ A = ψ A) (A : Finset X) (hA : Ivs σ A) : Mk σ k φ A = Mk σ k ψ A :=
  Finset.sum_congr rfl fun x _ => h _ (hA.sd (orb_iv σ x))

lemma Mks_congr (ρ : List ℕ) : ∀ (φ ψ : Finset X → ℝ), (∀ A, Ivs σ A → φ A = ψ A) → ∀ A, Ivs σ A → Mks σ ρ φ A = Mks σ ρ ψ A := by
  induction ρ with
  | nil => exact fun φ ψ h => h
  | cons k ρ ih => exact fun φ ψ h => ih _ _ (Mk_congr σ k φ ψ h)

lemma Mks_sum (ρ : List ℕ) : ∀ (m : ℕ) (φ : ℕ → Finset X → ℝ) (A : Finset X), Mks σ ρ (fun A => ∑ i ∈ Finset.range m, φ i A) A = ∑ i ∈ Finset.range m, Mks σ ρ (φ i) A := by
  induction ρ with
  | nil => exact fun m φ A => rfl
  | cons k ρ ih =>
    intro m φ A
    unfold Mks
    rw [← ih]
    congr 1
    funext A
    unfold Mk
    rw [Finset.sum_comm]

lemma Mks_mul (ρ : List ℕ) : ∀ (c : ℝ) (φ : Finset X → ℝ) (A : Finset X), Mks σ ρ (fun A => c * φ A) A = c * Mks σ ρ φ A := by
  induction ρ with
  | nil => exact fun c φ A => rfl
  | cons k ρ ih =>
    intro c φ A
    unfold Mks
    rw [← ih]
    congr 1
    funext A
    unfold Mk
    rw [Finset.mul_sum]

lemma Mks_app (ρ : List ℕ) (k : ℕ) : ∀ φ : Finset X → ℝ, Mks σ (ρ ++ [k]) φ = Mk σ k (Mks σ ρ φ) := by
  induction ρ with
  | nil => exact fun φ => rfl
  | cons k ρ ih => exact fun φ => ih _

/-- 长为 k 的圈上的点数。 -/
noncomputable def nb (k : ℕ) (A : Finset X) : ℕ := (A.filter fun x => ln σ x = k).card

lemma nb_sd {A : Finset X} (hA : Ivs σ A) {x : X} (hx : x ∈ A) (k : ℕ) : nb σ k (A \ orb σ x) + (if k = ln σ x then ln σ x else 0) = nb σ k A := by
  unfold nb
  have h1 : (A.filter fun y => ln σ y = k) = ((A \ orb σ x).filter fun y => ln σ y = k) ∪ ((orb σ x).filter fun y => ln σ y = k) := by
    rw [← Finset.filter_union, Finset.sdiff_union_of_subset (orb_sub σ hA hx)]
  rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
  congr 1
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun y hy => by rw [ln_eq σ hy, h], orb_card]
  · rw [Finset.filter_false_of_mem fun y hy => by rw [ln_eq σ hy]; exact fun h' => h h'.symm, Finset.card_empty]

lemma wq_sd {q : ℕ} (hq : 1 ≤ q) {A : Finset X} (hA : Ivs σ A) {x : X} (hx : x ∈ A) : wq σ q (A \ orb σ x) = wq σ q A / q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : wq σ q (orb σ x) = q := by
    unfold wq
    rw [Finset.prod_congr rfl fun y hy => by rw [ln_eq σ hy], Finset.prod_const, orb_card, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
      one_div, inv_mul_cancel₀ (by exact_mod_cast (ln_pos σ x).ne'), Real.rpow_one]
  rw [eq_div_iff hq0.ne']
  nth_rewrite 1 [← h1]
  exact Finset.prod_sdiff (orb_sub σ hA hx)

/-- 降阶乘型乘积。 -/
noncomputable def fa (a k : ℕ) (v : ℝ) : ℝ := ∏ i ∈ Finset.range a, (v - i*k)

lemma fa_succ (a k : ℕ) (v : ℝ) : fa (a+1) k v = v * fa a k (v-k) := by
  unfold fa
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; ring

/-- 多次去圈给出圈数的阶乘矩。 -/
theorem Mks_eval {q : ℕ} (hq : 1 ≤ q) (T : Finset ℕ) (ρ : List ℕ) : (∀ k ∈ ρ, k ∈ T) → ∀ A, Ivs σ A →
    Mks σ ρ (wq σ q) A = wq σ q A / (q:ℝ)^ρ.length * ∏ k ∈ T, fa (ρ.count k) k (nb σ k A) := by
  classical
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  induction ρ using List.reverseRecOn with
  | nil => intro _ A _; simp [Mks, fa]
  | append_singleton ρ k ih =>
    intro hT A hA
    have hk : k ∈ T := hT k (by simp)
    rw [Mks_app]
    unfold Mk
    have h1 : ∀ x ∈ A.filter (fun x => ln σ x = k), Mks σ ρ (wq σ q) (A \ orb σ x) =
        wq σ q A / (q:ℝ)^(ρ.length+1) * ((∏ j ∈ T.erase k, fa (ρ.count j) j (nb σ j A)) * fa (ρ.count k) k ((nb σ k A:ℝ) - k)) := by
      intro x hx
      obtain ⟨x1, x2⟩ := Finset.mem_filter.mp hx
      rw [ih (fun j hj => hT j (by simp [hj])) _ (hA.sd (orb_iv σ x)), wq_sd σ hq hA x1, ← Finset.mul_prod_erase _ _ hk]
      have e1 := nb_sd σ hA x1 k
      rw [ite_eq_left x2.symm, x2] at e1
      have e2 : ((nb σ k (A \ orb σ x):ℕ):ℝ) = (nb σ k A:ℝ) - k := by rw [← e1]; push_cast; ring
      have e3 : ∏ j ∈ T.erase k, fa (ρ.count j) j (nb σ j (A \ orb σ x)) = ∏ j ∈ T.erase k, fa (ρ.count j) j (nb σ j A) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have := nb_sd σ hA x1 j
        rw [ite_eq_right (by rw [x2]; exact Finset.ne_of_mem_erase hj)] at this
        rw [← this]; simp
      rw [e2, e3, pow_succ]
      field_simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_prod_erase _ _ hk, show (A.filter fun x => ln σ x = k).card = nb σ k A from rfl]
    have e4 : ∏ j ∈ T.erase k, fa ((ρ ++ [k]).count j) j (nb σ j A) = ∏ j ∈ T.erase k, fa (ρ.count j) j (nb σ j A) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [List.count_append, List.count_singleton]
      simp [(Finset.ne_of_mem_erase hj).symm]
    rw [e4, List.count_append, List.count_singleton_self, fa_succ, List.length_append, List.length_singleton]
    ring

/-- 圈数。 -/
lemma nb_dvd (k : ℕ) (A : Finset X) (hA : Ivs σ A) : ∃ n, nb σ k A = n*k := by
  classical
  refine ⟨((A.filter fun x => ln σ x = k).image (orb σ)).card, ?_⟩
  unfold nb
  rw [Finset.card_eq_sum_card_image (orb σ), Finset.sum_const_nat]
  intro O hO
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
  obtain ⟨x1, x2⟩ := Finset.mem_filter.mp hx
  rw [← x2, ← orb_card]
  congr 1
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩; rw [← h]; exact orb_self σ y
  · intro h; exact ⟨⟨orb_sub σ hA x1 h, by rw [ln_eq σ h, orb_card]⟩, orb_eq σ h⟩

end comb
end FCT
end

section
namespace FCT
open Function

section word
variable {X : Type} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) {r : ℕ} (M : Finset (Fin (r+1))) (z0 : Fin (r+1)) (hz0 : z0 ∈ M) (lam : Fin (r+1) → ℕ)

/-- 限定在不变集上的不变着色。 -/
def Pw (D : List (Fin (r+1))) (A : Finset X) (w : Wd X r) : Prop :=
  w ∘ σ = w ∧ (∀ x, x ∉ A → w x = z0) ∧ (∀ x ∈ A, w x ∈ M ∨ w x ∈ D) ∧ ∀ d ∈ D, (Finset.univ.filter fun x => w x = d).card = lam d

include hz0 in
open Classical in
lemma base (A : Finset X) (hA : Ivs σ A) : ((Finset.univ.filter (Pw σ M z0 lam [] A)).card : ℝ) = wq σ M.card A := by
  let τ : Equiv.Perm {x // x ∈ A} := σ.subtypePerm fun x => hA x
  have h := FSM.colorCount (C := {c // c ∈ M}) τ
  have h1 : ∀ x : {x // x ∈ A}, minimalPeriod τ x = ln σ x.1 := by
    intro x
    refine minimalPeriod_eq_minimalPeriod_iff.mpr fun n => ?_
    have h2 : ∀ n : ℕ, (τ^[n] x).1 = σ^[n] x.1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
    unfold IsPeriodicPt IsFixedPt
    rw [← h2]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have h3 : wq σ M.card A = ∏ x : {x // x ∈ A}, (Fintype.card {c // c ∈ M}:ℝ)^((1:ℝ)/minimalPeriod τ x) := by
    unfold wq
    rw [← Finset.prod_coe_sort A]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [h1, Fintype.card_coe]
  rw [h3, h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij' (fun w _ => fun x => if hx : w x.1 ∈ M then ⟨w x.1, hx⟩ else ⟨z0, hz0⟩) (fun u _ => fun x => if hx : x ∈ A then (u ⟨x, hx⟩).1 else z0) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨-, a1, a2, a3, -⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext x
    have : w (τ x).1 = w x.1 := congrFun a1 x.1
    simp only [Function.comp, this]
  · intro u hu
    have hu := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun x hx => dite_eq_right hx, fun x hx => Or.inl ?_, by simp⟩
    · funext x
      simp only [Function.comp]
      by_cases hx : x ∈ A
      · have hx' := (hA x).mpr hx
        rw [dite_eq_left hx, dite_eq_left hx']
        exact congrArg Subtype.val (congrFun hu ⟨x, hx⟩)
      · rw [dite_eq_right hx, dite_eq_right fun h => hx ((hA x).mp h)]
    · change (if hx : x ∈ A then (u ⟨x, hx⟩).1 else z0) ∈ M
      rw [dite_eq_left hx]; exact (u ⟨x, hx⟩).2
  · intro w hw
    obtain ⟨-, a1, a2, a3, -⟩ := Finset.mem_filter.mp hw
    funext x
    by_cases hx : x ∈ A
    · have := (a3 x hx).resolve_right (by simp)
      simp [hx, this]
    · simp [hx, a2 x hx]
  · intro u hu
    funext x
    simp

include hz0 in
open Classical in
/-- 着色计数等于逐次选不变集。 -/
theorem word (D : List (Fin (r+1))) : D.Nodup → (∀ d ∈ D, d ∉ M) → ∀ A, Ivs σ A →
    ((Finset.univ.filter (Pw σ M z0 lam D A)).card : ℝ) = hh σ M.card (D.map lam) A := by
  induction D with
  | nil => intro _ _ A hA; exact base σ M z0 hz0 lam A hA
  | cons d D ih =>
    intro hN hM A hA
    obtain ⟨hdD, hN'⟩ := List.nodup_cons.mp hN
    have hdM := hM d (by simp)
    have hdz : d ≠ z0 := fun h => hdM (h ▸ hz0)
    have hDz : ∀ d' ∈ D, d' ≠ z0 := fun d' hd' h => hM d' (by simp [hd']) (h ▸ hz0)
    have hDd : ∀ d' ∈ D, d' ≠ d := fun d' hd' h => hdD (h ▸ hd')
    rw [List.map_cons]
    change _ = ∑ S ∈ A.powerset.filter (fun S => Ivs σ S ∧ S.card = lam d), hh σ M.card (D.map lam) (A \ S)
    have h1 : ∀ S ∈ A.powerset.filter (fun S => Ivs σ S ∧ S.card = lam d), hh σ M.card (D.map lam) (A \ S) = ((Finset.univ.filter (Pw σ M z0 lam D (A \ S))).card : ℝ) := by
      intro S hS
      exact (ih hN' (fun d' hd' => hM d' (by simp [hd'])) _ (hA.sd (Finset.mem_filter.mp hS).2.1)).symm
    rw [Finset.sum_congr rfl h1, ← Nat.cast_sum, ← Finset.card_sigma]
    congr 1
    refine Finset.card_bij' (fun w _ => (⟨Finset.univ.filter fun x => w x = d, fun x => if w x = d then z0 else w x⟩ : (_ : Finset X) × Wd X r))
      (fun q _ => fun x => if x ∈ q.1 then d else q.2 x) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨-, a1, a2, a3, a4⟩ := Finset.mem_filter.mp hw
      have a1' : ∀ x, w (σ x) = w x := fun x => congrFun a1 x
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, fun x => ?_, a4 d (by simp)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun x hx => ?_, fun x hx => ?_, fun d' hd' => ?_⟩⟩
      · by_contra h
        exact hdz ((Finset.mem_filter.mp hx).2.symm.trans (a2 x h))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, a1']
      · funext x; simp only [Function.comp, a1']
      · change (if w x = d then z0 else w x) = z0
        split_ifs with h
        · rfl
        · refine a2 x fun hx' => hx (Finset.mem_sdiff.mpr ⟨hx', fun h' => h (Finset.mem_filter.mp h').2⟩)
      · obtain ⟨b1, b2⟩ := Finset.mem_sdiff.mp hx
        have b3 : w x ≠ d := fun h => b2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        change (if w x = d then z0 else w x) ∈ M ∨ (if w x = d then z0 else w x) ∈ D
        rw [ite_eq_right b3]
        exact (a3 x b1).imp_right fun h => (List.mem_cons.mp h).resolve_left b3
      · rw [← a4 d' (by simp [hd'])]
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · exact ⟨fun h' => absurd h'.symm (hDz d' hd'), fun h' => absurd (h'.symm.trans h) (hDd d' hd')⟩
        · exact Iff.rfl
    · rintro ⟨S, w⟩ hq
      obtain ⟨hS, hw⟩ := Finset.mem_sigma.mp hq
      obtain ⟨s1, s2, s3⟩ := Finset.mem_filter.mp hS
      have s1 := Finset.mem_powerset.mp s1
      obtain ⟨-, a1, a2, a3, a4⟩ := Finset.mem_filter.mp hw
      change ∀ x, x ∉ A \ S → w x = z0 at a2
      change ∀ x ∈ A \ S, w x ∈ M ∨ w x ∈ D at a3
      have a1' : ∀ x, w (σ x) = w x := fun x => congrFun a1 x
      have hwd : ∀ x, w x ≠ d := by
        intro x h
        by_cases hx : x ∈ A \ S
        · rcases a3 x hx with h' | h'
          · exact hdM (h ▸ h')
          · exact hdD (h ▸ h')
        · exact hdz (h.symm.trans (a2 x hx))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun x hx => ?_, fun x hx => ?_, fun d' hd' => ?_⟩
      · funext x
        change (if σ x ∈ S then d else w (σ x)) = if x ∈ S then d else w x
        rw [a1']; simp only [s2 x]
      · change (if x ∈ S then d else w x) = z0
        rw [ite_eq_right fun h => hx (s1 h)]
        exact a2 x fun h => hx (Finset.mem_sdiff.mp h).1
      · change (if x ∈ S then d else w x) ∈ M ∨ (if x ∈ S then d else w x) ∈ d :: D
        split_ifs with h
        · exact Or.inr (by simp)
        · exact (a3 x (Finset.mem_sdiff.mpr ⟨hx, h⟩)).imp_right fun h => List.mem_cons_of_mem _ h
      · change (Finset.univ.filter fun x => (if x ∈ S then d else w x) = d').card = lam d'
        rcases List.mem_cons.mp hd' with h | h
        · subst h
          rw [← s3]; congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · exact ⟨fun _ => h, fun _ => rfl⟩
          · exact ⟨fun h' => absurd h' (hwd x), fun h' => absurd h' h⟩
        · rw [← a4 d' h]; congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hx
          · refine ⟨fun h' => absurd h'.symm (hDd d' h), fun h' => ?_⟩
            have := a2 x fun h => (Finset.mem_sdiff.mp h).2 hx
            exact absurd (h'.symm.trans this) (hDz d' h)
          · exact Iff.rfl
    · intro w hw
      funext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact h.symm
      · rfl
    · rintro ⟨S, w⟩ hq
      obtain ⟨hS, hw⟩ := Finset.mem_sigma.mp hq
      obtain ⟨-, a1, a2, a3, a4⟩ := Finset.mem_filter.mp hw
      change ∀ x, x ∉ A \ S → w x = z0 at a2
      change ∀ x ∈ A \ S, w x ∈ M ∨ w x ∈ D at a3
      have hwd : ∀ x, w x ≠ d := by
        intro x h
        by_cases hx : x ∈ A \ S
        · rcases a3 x hx with h' | h'
          · exact hdM (h ▸ h')
          · exact hdD (h ▸ h')
        · exact hdz (h.symm.trans (a2 x hx))
      have e1 : (Finset.univ.filter fun x => (if x ∈ S then d else w x) = d) = S := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => rfl⟩
        · exact ⟨fun h' => absurd h' (hwd x), fun h' => absurd h' h⟩
      have e2 : (fun x => if (if x ∈ S then d else w x) = d then z0 else if x ∈ S then d else w x) = w := by
        funext x
        by_cases h : x ∈ S
        · simp only [h, ite_true]
          exact (a2 x fun h' => (Finset.mem_sdiff.mp h').2 h).symm
        · simp only [h, ite_false, hwd x]
      exact Sigma.ext e1 (heq_of_eq e2)

end word
end FCT
end

section
namespace FCT
open Matrix FDD FME Filter Topology

/-- 归一化期望（未除配分函数）。 -/
noncomputable def Ex (L : ℕ) [NeZero L] (β : ℝ) (f : Equiv.Perm (FSM.Tor L) → ℝ) : ℝ :=
  Real.exp (-3*((L^3:ℕ):ℝ)*β/2) * FSM.totf (FSM.tau L) (β/2) f

lemma Ex_mu (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) : ∃ μ : Equiv.Perm (FSM.Tor L) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∀ f, Ex L β f = ∑ σ, μ σ * f σ := by
  classical
  refine ⟨fun σ => Real.exp (-3*((L^3:ℕ):ℝ)*β/2) * FSM.ww (FSM.tau L) (β/2) σ, fun σ => mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => by dsimp only; split_ifs <;> norm_num)), fun f => ?_⟩
  unfold Ex
  rw [FSM.tot_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

lemma tr_repS (r L : ℕ) [NeZero L] (t : ℝ) (S : Finset (Wd (FSM.Tor L) r)) : Ex L t
    (fun σ => ∑ w ∈ S, if w ∘ σ = w then (1:ℝ) else 0) = ∑ w ∈ S, hk (GW r (FSM.tau L)) t w w := by
  have e : GW r (FSM.tau L) = gen fun i (w : Wd (FSM.Tor L) r) => w ∘ (FSM.tau L i).symm := by
    unfold GW; congr 1
  unfold Ex
  rw [FSM.tot_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [e, act_rep (fun σ (w : Wd (FSM.Tor L) r) => w ∘ σ.symm) (fun _ => rfl) (fun _ _ _ => rfl)]
  have h1 : (Fintype.card (FSM.Tor L × Fin 3):ℝ) = 3*((L^3:ℕ):ℝ) := by
    rw [Fintype.card_prod, cardT, Fintype.card_fin]; push_cast; ring
  rw [h1]
  congr 2
  · ring_nf
  · funext σ
    have : (w ∘ σ = w) = (w ∘ σ.symm = w) := propext ⟨fun h => by
      conv_lhs => rw [← h]
      funext x; simp, fun h => by
      conv_lhs => rw [← h]
      funext x; simp⟩
    simp only [this]

lemma Ex_word {r : ℕ} (L : ℕ) [NeZero L] (β : ℝ) (M : Finset (Fin (r+1))) (z0 : Fin (r+1)) (hz0 : z0 ∈ M) (lam : Fin (r+1) → ℕ)
    (D : List (Fin (r+1))) (hN : D.Nodup) (hD : ∀ d, d ∈ D ↔ d ∉ M) :
    Ex L β (fun σ => hh σ M.card (D.map lam) Finset.univ) = ∑ n ∈ NN M lam (L^3), FF r L (fun _ => n) β := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Wd (FSM.Tor L) r), S = Finset.univ.filter fun w => ∀ d, d ∉ M → cnt (bi L 1) w default d = lam d := ⟨_, rfl⟩
  have hcnt : ∀ (w : Wd (FSM.Tor L) r) d, cnt (bi L 1) w default d = (Finset.univ.filter fun x => w x = d).card := fun w d => by
    unfold cnt; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩
  have h1 : (fun σ : Equiv.Perm (FSM.Tor L) => hh σ M.card (D.map lam) Finset.univ) = fun σ : Equiv.Perm (FSM.Tor L) => ∑ w ∈ S, if w ∘ (σ : FSM.Tor L → FSM.Tor L) = w then (1:ℝ) else 0 := by
    funext σ
    rw [← word σ M z0 hz0 lam D hN (fun d hd => (hD d).mp hd) _ Ivs.univ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hS, Finset.filter_filter]
    congr 2; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pw, hcnt]
    constructor
    · exact fun h => ⟨fun d hd => h.2.2.2 d ((hD d).mpr hd), h.1⟩
    · refine fun h => ⟨h.2, fun x hx => absurd trivial hx, fun x _ => ?_, fun d hd => h.1 d ((hD d).mp hd)⟩
      by_cases hx : w x ∈ M
      · exact Or.inl hx
      · exact Or.inr ((hD _).mpr hx)
  rw [h1, tr_repS, ← Finset.sum_fiberwise_of_maps_to (t := NN M lam (L^3)) (g := fun w : Wd (Xt L) r => cnt (bi L 1) w default)
    fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨(tot_eq (bi L 1) w default).trans (cardT L), fun i _ => Finset.mem_univ i⟩, by
      rw [hS] at hw; exact (Finset.mem_filter.mp hw).2⟩]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 := (Finset.mem_filter.mp hn).2
  unfold FF Sn
  rw [Pc_trace, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS]
  constructor
  · rintro ⟨-, h⟩; funext B; rw [Subsingleton.elim B default]; exact h
  · intro h
    have h' := congrFun h default
    exact ⟨fun d hd => by rw [h']; exact hn2 d hd, h'⟩

section lim3
variable (β : ℕ → ℝ) (t : ℝ) (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l/((l:ℝ)+3)^2) atTop (𝓝 t)) (c : ℕ → ℝ)
    (hc : ∀ k, Tendsto (fun l => Fb (l+3) (β l) k) atTop (𝓝 (c k)))
    (hc2 : ∀ z, 0 < z → z < 1 → HasSum (fun k => c k * z^k) (Real.exp (SS t z)))

include hβ ht hlim hc hc2 in
theorem hh_lim (s : ℕ) (Λ : List ℕ) : Tendsto (fun l => Ex (l+3) (β l) (fun σ => hh σ (s+1) Λ Finset.univ)/(((l+3)^3+s).choose s:ℝ)) atTop
    (𝓝 (Real.exp (S0 t 1)^s * (Λ.map c).prod)) := by
  classical
  let r := s + Λ.length
  let ι : Fin (s+1) → Fin (r+1) := fun i => ⟨i, by have := i.2; omega⟩
  let κ : Fin Λ.length → Fin (r+1) := fun i => ⟨s+1+i, by have := i.2; omega⟩
  have hι : Function.Injective ι := fun a b h => Fin.ext (show a.1 = b.1 from congrArg (fun q : Fin (r+1) => q.1) h)
  have hκ : Function.Injective κ := fun a b h => Fin.ext (by have : s+1+a.1 = s+1+b.1 := congrArg (fun q : Fin (r+1) => q.1) h
                                                             omega)
  let M : Finset (Fin (r+1)) := Finset.univ.image ι
  let D := (List.finRange Λ.length).map κ
  let lam : Fin (r+1) → ℕ := fun d => Λ.getD (d.1-(s+1)) 0
  have hM : M.card = s+1 := by rw [Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have hMm : ∀ d : Fin (r+1), d ∈ M ↔ d.1 < s+1 := fun d => by
    simp only [M, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact i.2
    · intro h; exact ⟨⟨d.1, h⟩, rfl⟩
  have hDm : ∀ d, d ∈ D ↔ d ∉ M := fun d => by
    rw [hMm]
    simp only [D, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩; simp only [κ]; omega
    · intro h; have := d.2
      exact ⟨⟨d.1-(s+1), by omega⟩, Fin.ext (by simp only [κ]; omega)⟩
  have hN : D.Nodup := (List.nodup_finRange _).map hκ
  have hL : D.map lam = Λ := by
    simp only [D, List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [lam, κ, h2]
  have hz : ι 0 ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h1 := avgM β t hβ ht hlim c hc hc2 M hM lam
  have h2 : ∏ d ∈ Mᶜ, c (lam d) = (Λ.map c).prod := by
    have : Mᶜ = D.toFinset := by ext d; rw [Finset.mem_compl, List.mem_toFinset, hDm]
    rw [this, List.prod_toFinset _ hN]
    conv_rhs => rw [← hL]
    exact congrArg List.prod (List.map_map (f := lam) (g := c) (l := D)).symm
  rw [h2] at h1
  refine h1.congr fun l => ?_
  rw [← Ex_word (l+3) (β l) M (ι 0) hz lam D hN hDm, hL, hM]

variable (θ : ℕ → ℝ) (hc0 : c 0 = 1) (hθ : ∀ m : ℕ, (m:ℝ) * c m = ∑ i ∈ Finset.range m, θ (i+1) * c (m-(i+1)))

include hβ ht hlim hc hc2 hc0 hθ in
/-- 标记圈的极限。 -/
theorem Mks_lim (s : ℕ) (ρ : List ℕ) : (∀ k ∈ ρ, 1 ≤ k) → ∀ Λ : List ℕ,
    Tendsto (fun l => Ex (l+3) (β l) (fun σ => Mks σ ρ (hh σ (s+1) Λ) Finset.univ)/(((l+3)^3+s).choose s:ℝ)) atTop
      (𝓝 (Real.exp (S0 t 1)^s * (ρ.map θ).prod * (Λ.map c).prod)) := by
  induction ρ with
  | nil => intro _ Λ; simpa [Mks] using hh_lim β t hβ ht hlim c hc hc2 s Λ
  | cons k ρ ih =>
    intro hk
    have hρ : ∀ k ∈ ρ, 1 ≤ k := fun j hj => hk j (by simp [hj])
    have hk1 : 1 ≤ k := hk k (by simp)
    clear hk
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
    intro Λ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    obtain ⟨P, hP⟩ : ∃ P, P = Real.exp (S0 t 1)^s * (ρ.map θ).prod := ⟨_, rfl⟩
    have h1 := (ih hρ ((m+1) :: Λ)).const_mul ((m+1:ℕ):ℝ)
    have h2 : ∀ i ∈ Finset.range m, Tendsto (fun l => Ex (l+3) (β l) (fun σ => Mks σ ((i+1) :: ρ) (hh σ (s+1) ((m-i) :: Λ)) Finset.univ)/(((l+3)^3+s).choose s:ℝ)) atTop
        (𝓝 (P * θ (i+1) * (c (m-i) * (Λ.map c).prod))) := by
      intro i hi
      have := ihk (i+1) (by have := Finset.mem_range.mp hi; omega) (by omega) ((m-i) :: Λ)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons] at this
      rw [hP]
      convert this using 2
      ring
    have h3 := h1.sub (tendsto_finsetSum _ h2)
    rw [← hP] at h3
    have e1 : ((m+1:ℕ):ℝ) * (P * (((m+1) :: Λ).map c).prod) - ∑ i ∈ Finset.range m, P * θ (i+1) * (c (m-i) * (Λ.map c).prod) =
        Real.exp (S0 t 1)^s * (((m+1) :: ρ).map θ).prod * (Λ.map c).prod := by
      have := hθ (m+1)
      rw [Finset.sum_range_succ, Nat.sub_self, hc0, mul_one] at this
      have e2 : ∑ i ∈ Finset.range m, P * θ (i+1) * (c (m-i) * (Λ.map c).prod) = P * (Λ.map c).prod * ∑ i ∈ Finset.range m, θ (i+1) * c (m+1-(i+1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_add_right]; ring
      rw [e2, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      have e3 : ∑ i ∈ Finset.range m, θ (i+1) * c (m+1-(i+1)) = ((m+1:ℕ):ℝ) * c (m+1) - θ (m+1) := by rw [this]; ring
      rw [e3, hP]; ring
    rw [e1] at h3
    refine h3.congr fun l => ?_
    obtain ⟨μ, -, hμ⟩ := Ex_mu (l+3) (hβ l).le
    rw [← Finset.sum_div, ← mul_div_assoc, ← sub_div]
    congr 1
    simp only [hμ]
    rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e4 := Mks_congr σ ρ (fun A => ((m+1:ℕ):ℝ) * hh σ (s+1) ((m+1) :: Λ) A) _ (fun A hA => newton σ (s+1) (m+1) Λ A hA) _ Ivs.univ
    rw [Mks_mul, Mks_sum, Finset.sum_range_succ] at e4
    simp only [Nat.sub_self, Nat.add_sub_add_right] at e4
    have e5 : (fun A => hh σ (s+1) (0 :: Λ) A) = hh σ (s+1) Λ := funext fun A => hh_zero σ (s+1) Λ A
    change _ = ∑ i ∈ Finset.range m, Mks σ ((i+1) :: ρ) (hh σ (s+1) ((m-i) :: Λ)) Finset.univ + Mks σ ((m+1) :: ρ) (fun A => hh σ (s+1) (0 :: Λ) A) Finset.univ at e4
    rw [e5] at e4
    rw [← Finset.mul_sum, mul_left_comm, e4]
    ring

end lim3
end FCT
end

section
namespace FCT
open Filter Topology FDD

section ps

lemma ps_sum {a : ℕ → ℝ} (ha : ∀ z : ℝ, 0 < z → z < 1 → Summable fun k => a k * z^k) {R : ℝ} (h0 : 0 < R) (h1 : R < 1) :
    Summable fun k : ℕ => |((k:ℝ)+1) * a (k+1)| * R^k := by
  obtain ⟨S, hS1, hS2⟩ := exists_between h1
  have hSp : 0 < S := h0.trans hS1
  obtain ⟨B, hB⟩ := (ha S hSp hS2).tendsto_atTop_zero.abs.bddAbove_range
  have hB' : ∀ k, |a k| * S^k ≤ B := fun k => by
    have := hB ⟨k, rfl⟩
    simp only [abs_mul, abs_of_pos (pow_pos hSp k)] at this
    exact this
  have hx : R/S < 1 := (div_lt_one hSp).mpr hS1
  have hx0 : 0 < R/S := by positivity
  have g1 : Summable fun k : ℕ => ((k:ℝ)^1 * (R/S)^k) := summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx)
  have g2 : Summable fun k : ℕ => (R/S)^k := summable_geometric_of_lt_one hx0.le hx
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((g1.add g2).mul_left (B/S))
  have h2 := hB' (k+1)
  have h3 : |a (k+1)| ≤ B / S^(k+1) := by rw [le_div_iff₀ (by positivity)]; exact h2
  have h4 : (0:ℝ) ≤ (k:ℝ)+1 := by positivity
  rw [abs_mul, abs_of_nonneg h4]
  calc ((k:ℝ)+1) * |a (k+1)| * R^k ≤ ((k:ℝ)+1) * (B/S^(k+1)) * R^k := by gcongr
    _ = _ := by rw [div_pow, pow_succ]; field_simp

lemma ps_der {a : ℕ → ℝ} (ha : ∀ z : ℝ, 0 < z → z < 1 → Summable fun k => a k * z^k) {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    HasDerivAt (fun z => ∑' k, a k * z^k) (∑' k : ℕ, ((k:ℝ)+1) * a (k+1) * z^k) z := by
  obtain ⟨R, hR1, hR2⟩ := exists_between h1
  have hs := ps_sum ha (h0.trans hR1) hR2
  have hu : Summable fun k : ℕ => |(k:ℝ) * a k| * R^(k-1) := by
    refine (summable_nat_add_iff 1).mp (hs.congr fun k => ?_)
    push_cast; rfl
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun k z => a k * z^k) (g' := fun (k:ℕ) z => (k:ℝ) * a k * z^(k-1)) (t := Set.Ioo 0 R) (y₀ := z) (y := z)
    hu isOpen_Ioo isPreconnected_Ioo (fun k y _ => by
      have := (hasDerivAt_pow k y).const_mul (a k)
      convert this using 1; ring) (fun k y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy.1.le _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy.2.le _) (abs_nonneg _)) ⟨h0, hR1⟩ (ha z h0 h1) ⟨h0, hR1⟩
  convert h using 1
  have h3 : Summable fun k : ℕ => (k:ℝ) * a k * z^(k-1) := by
    refine Summable.of_norm_bounded hu fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0.le _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hR1.le _) (abs_nonneg _)
  rw [h3.tsum_eq_zero_add]
  simp

lemma ps_uniq0 {a : ℕ → ℝ} (ha : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun k => a k * z^k) 0) : a 0 = 0 := by
  have h1 := ps_sum (fun z h h' => (ha z h h').summable) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have h2 : Summable fun k : ℕ => |a (k+1)| * (1/2:ℝ)^k := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+1)]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [abs_nonneg (a (k+1))]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' k : ℕ, |a (k+1)| * (1/2:ℝ)^k := ⟨_, rfl⟩
  have h3 : ∀ z : ℝ, 0 < z → z ≤ 1/2 → |a 0| ≤ z * S := by
    intro z hz hz1
    have h4 := (ha z hz (by linarith))
    have h5 := (hasSum_nat_add_iff' 1).mpr h4
    simp only [Finset.sum_range_one, pow_zero, mul_one, zero_sub] at h5
    have h6 : Summable fun k : ℕ => z * (|a (k+1)| * (1/2:ℝ)^k) := h2.mul_left z
    have h7 := tsum_of_norm_bounded h6.hasSum fun k => (show ‖a (k+1) * z^(k+1)‖ ≤ z * (|a (k+1)| * (1/2:ℝ)^k) by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.le _), pow_succ]
      have := pow_le_pow_left₀ hz.le hz1 k
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg (a (k+1))) hz.le)
      linarith)
    rw [h5.tsum_eq, norm_neg, tsum_mul_left, ← hS] at h7
    exact h7
  have h4 : Tendsto (fun z : ℝ => z * S) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun z : ℝ => z * S) (𝓝 0) (𝓝 (0*S)) := (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h5 : |a 0| ≤ 0 := by
    refine ge_of_tendsto h4 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with z hz
    exact h3 z hz.1 hz.2.le
  exact abs_nonpos_iff.mp h5

lemma ps_uniq (n : ℕ) : ∀ {a : ℕ → ℝ}, (∀ z : ℝ, 0 < z → z < 1 → HasSum (fun k => a k * z^k) 0) → a n = 0 := by
  induction n with
  | zero => exact fun h => ps_uniq0 h
  | succ n ih =>
    intro a ha
    refine ih (a := fun k => a (k+1)) fun z hz hz1 => ?_
    have h5 := (hasSum_nat_add_iff' 1).mpr (ha z hz hz1)
    simp only [Finset.sum_range_one, pow_zero, mul_one, ps_uniq0 ha, sub_zero] at h5
    have h6 := h5.mul_left z⁻¹
    rw [mul_zero] at h6
    refine h6.congr_fun fun k => ?_
    rw [pow_succ]; field_simp

/-- 热核迹。 -/
noncomputable def thk (t : ℝ) (j : ℕ) : ℝ := ∑' k : Md, Real.exp (-t*j*En k)

/-- 指数生成函数的系数递推。 -/
theorem c_rec {c : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (hc2 : ∀ z, 0 < z → z < 1 → HasSum (fun k => c k * z^k) (Real.exp (SS t z))) (m : ℕ) :
    (m:ℝ) * c m = ∑ i ∈ Finset.range m, thk t (i+1) * c (m-(i+1)) := by
  rcases m with _ | n
  · simp
  let b : ℕ → ℝ := fun k => if k = 0 then 0 else thk t k / k
  have hth : ∀ j : ℕ, thk t (j+1) = Th (((j:ℝ)+1)*t)^3 := by
    intro j
    have h := En_sum (show 0 < ((j:ℝ)+1)*t by positivity)
    unfold thk
    rw [← h.tsum_eq]
    refine tsum_congr fun k => ?_
    congr 1; push_cast; ring
  have hy : ∀ x, Real.exp (-t * En x) ≤ 1 := fun x => Real.exp_le_one_iff.mpr (by nlinarith [En_nonneg x])
  have hb : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun k => b k * z^k) (SS t z) := by
    intro z hz hz1
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, b, ite_true, zero_mul, sub_zero]
    rw [SS_eq ht hz hz1]
    have hs : Summable fun j : ℕ => z^(j+1)/((j:ℝ)+1) * Th (((j:ℝ)+1)*t)^3 := by
      have h0 : 0 ≤ Th t^3 := by rw [← (En_sum ht).tsum_eq]; exact tsum_nonneg fun _ => (Real.exp_pos _).le
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (((summable_geometric_of_lt_one hz.le hz1).mul_left z).mul_right (Th t^3))
      · rw [← hth]; unfold thk; exact mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le)
      · have h1 : Th (((j:ℝ)+1)*t)^3 ≤ Th t^3 := by
          rw [← (En_sum ht).tsum_eq, ← (En_sum (show 0 < ((j:ℝ)+1)*t by positivity)).tsum_eq]
          refine (En_sum (show 0 < ((j:ℝ)+1)*t by positivity)).summable.tsum_le_tsum (fun k => Real.exp_le_exp.mpr ?_) (En_sum ht).summable
          have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (mul_nonneg ht.le (En_nonneg k))
          nlinarith
        have h2 : z^(j+1)/((j:ℝ)+1) ≤ z*z^j := by
          rw [pow_succ, mul_comm]
          exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have h3 : 0 ≤ Th (((j:ℝ)+1)*t)^3 := by rw [← hth]; exact tsum_nonneg fun _ => (Real.exp_pos _).le
        exact mul_le_mul h2 h1 h3 (by positivity)
    refine hs.hasSum.congr_fun fun j => ?_
    simp only [Nat.succ_ne_zero, ite_false, hth]
    push_cast; ring
  have key : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun k : ℕ => (((k:ℝ)+1) * c (k+1) - ∑ i ∈ Finset.range (k+1), thk t (i+1) * c (k-i)) * z^k) 0 := by
    intro z hz hz1
    have d1 := ps_der (fun z h h' => (hc2 z h h').summable) hz hz1
    have d2 := (ps_der (fun z h h' => (hb z h h').summable) hz hz1).exp
    have d3 : (fun z => ∑' k, c k * z^k) =ᶠ[𝓝 z] fun z => Real.exp (∑' k, b k * z^k) := by
      filter_upwards [Ioo_mem_nhds hz hz1] with w hw
      rw [(hc2 w hw.1 hw.2).tsum_eq, (hb w hw.1 hw.2).tsum_eq]
    have d4 := d1.unique (d2.congr_of_eventuallyEq d3)
    have e0 : ∀ k : ℕ, ((k:ℝ)+1) * b (k+1) = thk t (k+1) := fun k => by
      simp only [b, Nat.succ_ne_zero, ite_false]; push_cast; field_simp
    simp only [e0] at d4
    have s1 : Summable fun k : ℕ => ((k:ℝ)+1) * c (k+1) * z^k := by
      refine Summable.of_norm_bounded (ps_sum (fun z h h' => (hc2 z h h').summable) hz hz1) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz k)]
    have s2 : Summable fun k : ℕ => thk t (k+1) * z^k := by
      refine Summable.of_norm_bounded (ps_sum (fun z h h' => (hb z h h').summable) hz hz1) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz k), e0]
    have s3 := (hc2 z hz hz1).summable
    have p1 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm s2.norm s3.norm
    have p2 := (summable_norm_sum_mul_range_of_summable_norm s2.norm s3.norm).of_norm
    have p3 : ∀ k : ℕ, ∑ i ∈ Finset.range (k+1), thk t (i+1) * z^i * (c (k-i) * z^(k-i)) = (∑ i ∈ Finset.range (k+1), thk t (i+1) * c (k-i)) * z^k := by
      intro k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : z^k = z^i * z^(k-i) := by rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [this]; ring
    simp only [p3] at p1 p2
    have q := s1.hasSum.sub p2.hasSum
    rw [← p1, d4, (hb z hz hz1).tsum_eq, (hc2 z hz hz1).tsum_eq, mul_comm, sub_self] at q
    refine q.congr_fun fun k => ?_
    ring
  have := ps_uniq n key
  push_cast
  linarith

end ps

section poi

lemma alt (m K : ℕ) : ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * ((m+1).choose k:ℝ) = (-1)^K * (m.choose K:ℝ) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring

/-- 邦费罗尼夹逼。 -/
lemma bonf (a n K : ℕ) : |(if n = a then (1:ℝ) else 0) - ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * (((a+k).choose a:ℝ) * (n.choose (a+k):ℝ))| ≤ ((a+(K+1)).choose a:ℝ) * (n.choose (a+(K+1)):ℝ) := by
  rcases lt_or_ge n a with h | h
  · rw [ite_eq_right (by omega), Finset.sum_eq_zero fun k _ => by rw [Nat.choose_eq_zero_of_lt (show n < a+k by omega)]; simp]
    simp; positivity
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : ∀ k, ((a+k).choose a:ℝ) * ((a+m).choose (a+k):ℝ) = ((a+m).choose a:ℝ) * (m.choose k:ℝ) := by
      intro k
      rcases le_or_gt k m with hk | hk
      · have := Nat.choose_mul (n := a+m) (show a ≤ a+k by omega)
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
        rw [mul_comm]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (show a+m < a+k by omega)]; simp
    simp only [h1, mul_left_comm _ ((a+m).choose a:ℝ)]
    rw [← Finset.mul_sum]
    rcases m with _ | m
    · have : ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * ((0:ℕ).choose k:ℝ) = 1 := by
        rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]; simp) (by simp)]; simp
      rw [this]; simp
    · rw [ite_eq_right (by omega), alt, zero_sub, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Nat.choose_succ_succ]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (m.choose (K+1))]

variable {Ω : ℕ → Type} [∀ l, Fintype (Ω l)] (μ : ∀ l, Ω l → ℝ) (hμ : ∀ l σ, 0 ≤ μ l σ)

include hμ in
/-- 单坐标：阶乘矩收敛推出点概率收敛。 -/
lemma pois1 (F : ∀ l, Ω l → ℝ) (hF : ∀ l σ, 0 ≤ F l σ) (N : ∀ l, Ω l → ℕ) (G u : ℝ)
    (h : ∀ m : ℕ, Tendsto (fun l => ∑ σ, μ l σ * (F l σ * ((N l σ).choose m:ℝ))) atTop (𝓝 (G * (u^m/(m.factorial:ℝ))))) (a : ℕ) :
    Tendsto (fun l => ∑ σ, μ l σ * (F l σ * if N l σ = a then (1:ℝ) else 0)) atTop (𝓝 (G * (Real.exp (-u) * u^a/(a.factorial:ℝ)))) := by
  have hch : ∀ k : ℕ, ((a+k).choose a:ℝ) * (u^(a+k)/((a+k).factorial:ℝ)) = u^a/(a.factorial:ℝ) * (u^k/(k.factorial:ℝ)) := by
    intro k
    have h1 : ((a+k).choose a:ℝ) * (a.factorial:ℝ) * (k.factorial:ℝ) = ((a+k).factorial:ℝ) := by
      rw [Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a k
    rw [← h1, pow_add]
    have : (0:ℝ) < ((a+k).choose a:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    field_simp
  obtain ⟨W, hW⟩ : ∃ W, W = G * (u^a/(a.factorial:ℝ)) := ⟨_, rfl⟩
  have e1 : Tendsto (fun K : ℕ => W * (u^(K+1)/((K+1).factorial:ℝ))) atTop (𝓝 0) := by
    have := ((FloorSemiring.tendsto_pow_div_factorial_atTop u).comp (tendsto_add_atTop_nat 1)).const_mul W
    rw [mul_zero] at this; exact this
  have e2 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K+1), W * ((-u)^k/(k.factorial:ℝ))) atTop (𝓝 (W * Real.exp (-u))) := by
    have h1 : HasSum (fun k : ℕ => (-u)^k/(k.factorial:ℝ)) (Real.exp (-u)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-u)
    exact ((h1.mul_left W).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have e3 : G * (Real.exp (-u) * u^a/(a.factorial:ℝ)) = W * Real.exp (-u) := by rw [hW]; ring
  rw [e3]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K, k1, k2⟩ := (((Metric.tendsto_nhds.mp e1) (ε/4) (by positivity)).and ((Metric.tendsto_nhds.mp e2) (ε/4) (by positivity))).exists
  have g1 := (h (a+(K+1))).const_mul ((a+(K+1)).choose a:ℝ)
  rw [show ((a+(K+1)).choose a:ℝ) * (G * (u^(a+(K+1))/((a+(K+1)).factorial:ℝ))) = W * (u^(K+1)/((K+1).factorial:ℝ)) by rw [mul_left_comm, hch, hW]; ring] at g1
  have g2 := tendsto_finsetSum (Finset.range (K+1)) fun k _ => (h (a+k)).const_mul ((-1:ℝ)^k * ((a+k).choose a:ℝ))
  rw [Finset.sum_congr rfl fun k _ => show (-1:ℝ)^k * ((a+k).choose a:ℝ) * (G * (u^(a+k)/((a+k).factorial:ℝ))) = W * ((-u)^k/(k.factorial:ℝ)) by
    rw [mul_assoc, mul_left_comm _ G, hch, hW, neg_pow]; ring] at g2
  filter_upwards [(Metric.tendsto_nhds.mp g1) (ε/4) (by positivity), (Metric.tendsto_nhds.mp g2) (ε/4) (by positivity)] with l l1 l2
  rw [Real.dist_eq] at k1 k2 l1 l2 ⊢
  have m1 : |∑ σ, μ l σ * (F l σ * if N l σ = a then (1:ℝ) else 0) - ∑ k ∈ Finset.range (K+1), (-1:ℝ)^k * ((a+k).choose a:ℝ) * ∑ σ, μ l σ * (F l σ * ((N l σ).choose (a+k):ℝ))| ≤
      ((a+(K+1)).choose a:ℝ) * ∑ σ, μ l σ * (F l σ * ((N l σ).choose (a+(K+1)):ℝ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    have m2 := mul_le_mul_of_nonneg_left (bonf a (N l σ) K) (mul_nonneg (hμ l σ) (hF l σ))
    rw [← abs_of_nonneg (mul_nonneg (hμ l σ) (hF l σ)), ← abs_mul, abs_of_nonneg (mul_nonneg (hμ l σ) (hF l σ))] at m2
    refine le_trans (le_of_eq ?_) (m2.trans (le_of_eq (by ring)))
    congr 1
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have a1 := abs_lt.mp k1
  have a2 := abs_lt.mp k2
  have a3 := abs_lt.mp l1
  have a4 := abs_lt.mp l2
  have a5 := abs_le.mp m1
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

include hμ in
/-- 联合泊松极限。 -/
theorem poisJ {d : ℕ} (N : ∀ l, Ω l → Fin d → ℕ) (G : ℝ) (u : Fin d → ℝ)
    (h : ∀ b : Fin d → ℕ, Tendsto (fun l => ∑ σ, μ l σ * ∏ j, ((N l σ j).choose (b j):ℝ)) atTop (𝓝 (G * ∏ j, (u j^b j/((b j).factorial:ℝ))))) (a : Fin d → ℕ) :
    Tendsto (fun l => ∑ σ, μ l σ * if ∀ j, N l σ j = a j then (1:ℝ) else 0) atTop (𝓝 (G * ∏ j, (Real.exp (-u j) * u j^a j/((a j).factorial:ℝ)))) := by
  classical
  have key : ∀ T : Finset (Fin d), ∀ b : Fin d → ℕ, Tendsto (fun l => ∑ σ, μ l σ * ∏ j, if j ∈ T then (if N l σ j = a j then (1:ℝ) else 0) else ((N l σ j).choose (b j):ℝ)) atTop
      (𝓝 (G * ∏ j, if j ∈ T then (Real.exp (-u j) * u j^a j/((a j).factorial:ℝ)) else (u j^b j/((b j).factorial:ℝ)))) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro b; simpa using h b
    | insert i T hi ih =>
      intro b
      have h1 := pois1 μ hμ (fun l σ => ∏ j ∈ Finset.univ.erase i, if j ∈ T then (if N l σ j = a j then (1:ℝ) else 0) else ((N l σ j).choose (b j):ℝ))
        (fun l σ => Finset.prod_nonneg fun j _ => by split_ifs <;> positivity) (fun l σ => N l σ i)
        (G * ∏ j ∈ Finset.univ.erase i, if j ∈ T then (Real.exp (-u j) * u j^a j/((a j).factorial:ℝ)) else (u j^b j/((b j).factorial:ℝ))) (u i) (fun m => ?_) (a i)
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        convert h1 using 1
        · funext l
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left (Finset.mem_insert_self i T), mul_comm (ite _ _ _)]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [Finset.mem_insert, Finset.ne_of_mem_erase hj, false_or]
        · rw [ite_eq_left (Finset.mem_insert_self i T), mul_comm (Real.exp (-u i) * u i^a i/((a i).factorial:ℝ)), mul_assoc]
          congr 3
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [Finset.mem_insert, Finset.ne_of_mem_erase hj, false_or]
      · have h2 := ih (Function.update b i m)
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h2
        convert h2 using 1
        · funext l
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_right hi, Function.update_self, mul_comm ((N l σ i).choose m:ℝ)]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        · rw [ite_eq_right hi, Function.update_self, mul_comm (u i^m/(m.factorial:ℝ)), mul_assoc]
          congr 3
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have := key Finset.univ a
  simp only [Finset.mem_univ, ite_true] at this
  refine this.congr fun l => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_ite_zero]
  simp

end poi
end FCT
end

section
namespace FCT
open FDD FME Filter Topology

lemma exl {d : ℕ} (b : Fin d → ℕ) : ∃ ρ : List ℕ, (∀ k ∈ ρ, k ∈ (Finset.univ : Finset (Fin d)).image fun j => j.val+1) ∧ (∀ j : Fin d, ρ.count (j.val+1) = b j) := by
  classical
  refine ⟨(∑ j : Fin d, Multiset.replicate (b j) (j.val+1)).toList, fun k hk => ?_, fun j => ?_⟩
  · rw [Multiset.mem_toList, Multiset.mem_sum] at hk
    obtain ⟨j, hj, h⟩ := hk
    rw [Multiset.eq_of_mem_replicate h]
    exact Finset.mem_image_of_mem _ hj
  · rw [← Multiset.coe_count, Multiset.coe_toList, Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [Finset.sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (Fin.ext (Nat.succ_injective h))) (fun h => absurd (Finset.mem_univ j) h)]
    simp

lemma lprod {d : ℕ} (ρ : List ℕ) (h : ∀ k ∈ ρ, k ∈ (Finset.univ : Finset (Fin d)).image fun j => j.val+1) (f : ℕ → ℝ) :
    (ρ.map f).prod = ∏ j : Fin d, f (j.val+1)^ρ.count (j.val+1) := by
  classical
  have h1 : (ρ.map f).prod = ∏ k ∈ (Finset.univ : Finset (Fin d)).image fun j => j.val+1, f k^ρ.count k := by
    rw [Finset.prod_list_map_count]
    refine Finset.prod_subset (fun k hk => h k (List.mem_toFinset.mp hk)) fun k _ hk => ?_
    rw [List.count_eq_zero_of_not_mem fun h' => hk (List.mem_toFinset.mpr h'), pow_zero]
  rw [h1, Finset.prod_image fun a _ b _ h => Fin.ext (Nat.succ_injective h)]

lemma fa_choose (b k n : ℕ) : fa b k ((n*k:ℕ):ℝ) = (k:ℝ)^b * (b.factorial:ℝ) * (n.choose b:ℝ) := by
  have h1 : fa b k ((n*k:ℕ):ℝ) = (k:ℝ)^b * (n.descFactorial b:ℝ) := by
    induction b with
    | zero => simp [fa]
    | succ b ih =>
      unfold fa at ih ⊢
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      rcases le_or_gt b n with h | h
      · push_cast [Nat.cast_sub h]; ring
      · rw [Nat.descFactorial_of_lt h]; simp
  rw [h1, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring

/-- 短圈的联合泊松律，抽象形式。 -/
theorem poissonEx (β : ℕ → ℝ) (t : ℝ) (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Tendsto (fun l : ℕ => β l/((l:ℝ)+3)^2) atTop (𝓝 t)) (s d : ℕ) (a : Fin d → ℕ) :
    Tendsto (fun l => Ex (l+3) (β l) (fun σ => if ∀ j : Fin d, nb σ (j.val+1) Finset.univ = (j.val+1)*a j then wq σ (s+1) Finset.univ else 0) / Ex (l+3) (β l) (fun σ => wq σ (s+1) Finset.univ))
      atTop (𝓝 (∏ j : Fin d, (Real.exp (-(((s+1:ℕ):ℝ)*thk t (j.val+1)/((j.val:ℝ)+1))) * (((s+1:ℕ):ℝ)*thk t (j.val+1)/((j.val:ℝ)+1))^a j/((a j).factorial:ℝ)))) := by
  classical
  obtain ⟨c, hc0, hc1, hc2⟩ := fixed_lim β t hβ ht hlim
  have c0 : c 0 = 1 := by
    have h1 := Ds_lim β t hβ ht hlim c hc1 0
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun l => ?_)
    have a1 : ∀ x y, hk (GB 0 (FSM.tau (l+3))) (β l) x y = 1 := by
      intro x y
      have h := hk_row (GB 0 (FSM.tau (l+3))) (gen_row _) (β l) x
      rw [Fintype.sum_eq_single y fun v hv => absurd (Subsingleton.elim v y) hv] at h
      exact h
    unfold Ds
    simp only [a1]; simp
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.exp (S0 t 1)^s := ⟨_, rfl⟩
  have hκp : 0 < κ := by rw [hκ]; positivity
  have hq0 : (0:ℝ) < ((s+1:ℕ):ℝ) := by positivity
  have hM := Mks_lim β t hβ ht hlim c hc1 hc2 (thk t) c0 (fun m => c_rec ht hc2 m) s
  choose μ hμ0 hμ using fun l => Ex_mu (l+3) (hβ l).le
  choose N hN using fun (l : ℕ) (σ : Equiv.Perm (FSM.Tor (l+3))) (j : Fin d) => nb_dvd σ (j.val+1) Finset.univ Ivs.univ
  have hNp : ∀ l : ℕ, (0:ℝ) < (((l+3)^3+s).choose s:ℝ) := fun l => by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have hwq : ∀ {l : ℕ} (σ : Equiv.Perm (FSM.Tor (l+3))), 0 ≤ wq σ (s+1) Finset.univ := fun σ => Finset.prod_nonneg fun _ _ => by positivity
  have h1 := poisJ (Ω := fun l => Equiv.Perm (FSM.Tor (l+3))) (fun l σ => μ l σ * wq σ (s+1) Finset.univ / (((l+3)^3+s).choose s:ℝ))
    (fun l σ => div_nonneg (mul_nonneg (hμ0 l σ) (hwq σ)) (hNp l).le) N κ (fun j => ((s+1:ℕ):ℝ)*thk t (j.val+1)/((j.val:ℝ)+1)) (fun b => ?_) a
  · have h2 := hM [] (by simp) []
    simp only [List.map_nil, List.prod_nil, mul_one, ← hκ] at h2
    have h3 := h1.div h2 hκp.ne'
    rw [mul_div_cancel_left₀ _ hκp.ne'] at h3
    refine h3.congr fun l => ?_
    have e1 : Ex (l+3) (β l) (fun σ => Mks σ [] (hh σ (s+1) []) Finset.univ) = Ex (l+3) (β l) (fun σ => wq σ (s+1) Finset.univ) := rfl
    have e2 : ∑ σ, μ l σ * wq σ (s+1) Finset.univ / (((l+3)^3+s).choose s:ℝ) * (if ∀ j, N l σ j = a j then (1:ℝ) else 0) =
        Ex (l+3) (β l) (fun σ => if ∀ j : Fin d, nb σ (j.val+1) Finset.univ = (j.val+1)*a j then wq σ (s+1) Finset.univ else 0) / (((l+3)^3+s).choose s:ℝ) := by
      rw [hμ, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have e3 : (∀ j, N l σ j = a j) ↔ ∀ j : Fin d, nb σ (j.val+1) Finset.univ = (j.val+1)*a j := by
        refine forall_congr' fun j => ?_
        rw [hN, mul_comm (j.val+1)]
        exact ⟨fun h => by rw [h], fun h => Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h⟩
      simp only [e3]
      split_ifs <;> ring
    simp only [Pi.div_apply]
    rw [e1, e2, div_div_div_cancel_right₀ (hNp l).ne']
  · obtain ⟨ρ, hρ1, hρ2⟩ := exl b
    have hρ0 : ∀ k ∈ ρ, 1 ≤ k := fun k hk => by
      obtain ⟨j, -, h⟩ := Finset.mem_image.mp (hρ1 k hk)
      omega
    have h2 := hM ρ hρ0 []
    simp only [List.map_nil, List.prod_nil, mul_one, ← hκ] at h2
    rw [lprod ρ hρ1] at h2
    simp only [hρ2] at h2
    have hlen : ((s+1:ℕ):ℝ)^ρ.length = ∏ j : Fin d, ((s+1:ℕ):ℝ)^b j := by
      have := lprod ρ hρ1 fun _ => ((s+1:ℕ):ℝ)
      simp only [hρ2, List.map_const', List.prod_replicate] at this
      exact this
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∏ j : Fin d, (((s+1:ℕ):ℝ)^b j / (((j.val+1:ℕ):ℝ)^b j * ((b j).factorial:ℝ))) := ⟨_, rfl⟩
    have h3 := h2.const_mul Q
    have e1 : Q * (κ * ∏ j : Fin d, thk t (j.val+1)^b j) = κ * ∏ j : Fin d, ((((s+1:ℕ):ℝ)*thk t (j.val+1)/((j.val:ℝ)+1))^b j/((b j).factorial:ℝ)) := by
      rw [hQ, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [div_pow, mul_pow]; push_cast; field_simp
    rw [e1] at h3
    refine h3.congr fun l => ?_
    rw [hμ, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e2 := Mks_eval σ (q := s+1) (by omega) _ ρ hρ1 Finset.univ Ivs.univ
    rw [Finset.prod_image fun a _ b _ h => Fin.ext (Nat.succ_injective h)] at e2
    simp only [hρ2, hN, fa_choose] at e2
    have e3 : Mks σ ρ (hh σ (s+1) []) Finset.univ = Mks σ ρ (wq σ (s+1)) Finset.univ := rfl
    rw [e3, e2, hlen]
    have e4 : Q * ((∏ j : Fin d, ((s+1:ℕ):ℝ)^b j)⁻¹ * ∏ j : Fin d, (((j.val+1:ℕ):ℝ)^b j * ((b j).factorial:ℝ) * ((N l σ j).choose (b j):ℝ))) = ∏ j : Fin d, ((N l σ j).choose (b j):ℝ) := by
      rw [hQ, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      field_simp
    rw [← e4]; ring

end FCT
end

theorem Conjectures.EdgePublic.FerroShortCyclePoissonLaw : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let weight := fun {l : ℕ} (q : ℕ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (q:ℝ)^((1:ℝ)/len σ x)

let modes := Fin 3 → ℤ
let energy := fun x : modes => 2*Real.pi^2*(∑ i, (x i:ℝ)^2)
let ht := fun (t : ℝ) (j : ℕ) => ∑' k : modes, Real.exp (-t*j*energy k)
∀ (β : ℕ → ℝ) (t : ℝ), (∀ l, 0 < β l) → 0 < t →
 Filter.Tendsto (fun l => β l/R l^2) Filter.atTop (nhds t) →

∀ q : ℕ, 1 ≤ q → ∀ (d : ℕ) (a : Fin d → ℕ),
 let f := fun {l : ℕ} (σ : Equiv.Perm (X l)) => ∀ j : Fin d,
  (Finset.univ.filter (fun x => len σ x = j.val+1)).card = (j.val+1)*a j
 let u := fun j : Fin d => q*ht t (j.val+1)/((j.val:ℝ)+1)
 Filter.Tendsto (fun l => bg l (β l) (fun σ => if f σ then weight q σ else 0)/bg l (β l) (weight q))
 Filter.atTop (nhds (∏ j, Real.exp (-u j)*u j^(a j)/(a j).factorial)))) := by
  classical
  intro X E V tip net len wt tot av R gap bg Z weight modes energy ht β t hβ ht0 hlim q hq d a f u
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hlen : ∀ {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l), len σ x = FCT.ln σ x := by
    intro l σ x
    have hp := FSM.period (X := FSM.Tor (l+3)) σ x
    rw [FDD.cardT] at hp
    refine Eq.trans ?_ hp
    simp only [len, V]
  have hw : ∀ {l : ℕ} (σ : Equiv.Perm (X l)), weight (s+1) σ = FCT.wq σ (s+1) Finset.univ := by
    intro l σ
    simp only [weight, hlen]; rfl
  have hf : ∀ {l : ℕ} (σ : Equiv.Perm (X l)), f σ ↔ ∀ j : Fin d, FCT.nb σ (j.val+1) Finset.univ = (j.val+1)*a j := by
    intro l σ
    simp only [f, hlen]; rfl
  refine (FCT.poissonEx β t hβ ht0 hlim s d a).congr fun l => ?_
  have h1 : (fun σ : Equiv.Perm (X l) => if f σ then weight (s+1) σ else 0) = fun σ => if ∀ j : Fin d, FCT.nb σ (j.val+1) Finset.univ = (j.val+1)*a j then FCT.wq σ (s+1) Finset.univ else 0 := by
    funext σ
    simp only [hf, hw]
  have h2 : (weight (s+1) : Equiv.Perm (X l) → ℝ) = fun σ => FCT.wq σ (s+1) Finset.univ := funext fun σ => hw σ
  have h3 : ∀ g : Equiv.Perm (X l) → ℝ, bg l (β l) g = FCT.Ex (l+3) (β l) g := fun g => rfl
  have k1 := (h3 _).trans (congrArg (FCT.Ex (l+3) (β l)) h1)
  have k2 := (h3 _).trans (congrArg (FCT.Ex (l+3) (β l)) h2)
  rw [← k1, ← k2]
