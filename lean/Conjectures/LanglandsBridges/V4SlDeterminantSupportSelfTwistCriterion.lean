import Mathlib
import Conjectures.LanglandsBridges.V4SlBalancedTracesExcursionRestriction.Backward
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4SlDeterminantSupportSelfTwistCriterion : (by
  classical
  exact
    ∀ (k Γ C G I : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
      [CommGroup C] [Finite C] [Group G]
      (n : ℕ) (ρ : Γ →* (Matrix (Fin n) (Fin n) k)ˣ)
      (δ : Γ →* C) (γ : I → Γ) (q : G →* C)
      (L D J : Subgroup G) (f : G → ℂ)
      (T : I → Module.End ℂ (G → ℂ)) (z : I → ℂ),
    let M := Matrix (Fin n) (Fin n) k
    let stable := fun V : Submodule k (Fin n → k) =>
      ∀ g x, x ∈ V → (ρ g).val.mulVec x ∈ V
    let self := fun χ : C →* kˣ => ∃ P : Mˣ, ∀ g : Γ,
      P.val * (ρ g).val = (χ (δ g) : k) • ((ρ g).val * P.val)
    let H := Subgroup.closure {c : C | ∃ i : I, δ (γ i) = c ∧ (ρ (γ i)).val.trace ≠ 0}
    let seen := fun c : C => ∃ g, q g = c ∧ f g ≠ 0
    2 ≤ n → (∀ V, stable V → ∃ W, stable W ∧ IsCompl V W) →
    Continuous (fun g => (ρ g).val.trace) → (∀ c, IsOpen {g : Γ | δ g = c}) →
    (∀ N : Subgroup Γ, N.Normal → IsOpen (N : Set Γ) →
      ∀ a : Γ, ∃ (i : I) (h : Γ), a⁻¹ * (h * γ i * h⁻¹) ∈ N) →
    D ≤ q.ker →
    (∀ g, q g = 1 → ∃ l ∈ L, ∃ a ∈ D, ∃ j ∈ J, g = l*a*j) →
    (∀ l ∈ L, ∀ j ∈ J, ∀ g, f (l*g*j) ≠ 0 → f g ≠ 0) →
    (∀ i (y : G → ℂ) (g : G),
      (∀ h, q h = q g * δ (γ i) → y h = 0) → T i y g = 0) →
    (∀ i, z i ≠ 0 ↔ (ρ (γ i)).val.trace ≠ 0) →
    (∀ i, ∃ m : ℕ, 0 < m ∧ ((T i - z i • (1 : Module.End ℂ (G → ℂ))) ^ m) f = 0) →
    (∀ c : C, c ∈ H ↔ (∀ χ, self χ → χ c = 1)) ∧
    (∀ c : C, ∀ h ∈ H, seen (c*h) ↔ seen c) ∧
    ((∃ a ∈ D, f a ≠ 0) ↔ (∃ g, f g ≠ 0 ∧ ∀ χ, self χ → χ (q g) = 1)) ∧
    (f ≠ 0 → (∀ χ, self χ → χ = 1) → ∃ a ∈ D, f a ≠ 0)) := by
  classical
  intro k Γ C G I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n ρ δ γ q L D J f T z M stable self H seen
    hn ss ct od dense hd ker sat shift hz eig
  have tr (h g : Γ) : (ρ (h*g*h⁻¹)).val.trace = (ρ g).val.trace := by
    rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,Matrix.trace_mul_cycle,
      Units.inv_mul,one_mul]
  have sc (χ : C →* kˣ) : self χ ↔ H ≤ χ.ker := by
    constructor
    · rintro ⟨p,hp⟩
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl,hi⟩
      have he := congrArg (fun a : M => (a*(p⁻¹).val).trace) (hp (γ i))
      rw [Matrix.trace_mul_cycle,Units.inv_mul,one_mul,smul_mul_assoc,mul_assoc,Units.mul_inv,
        mul_one,Matrix.trace_smul,smul_eq_mul] at he
      exact MonoidHom.mem_ker.mpr (Units.ext <| mul_right_cancel₀ hi (he.symm.trans (one_mul _).symm))
    intro h
    apply BR.backward (χ.comp δ) ρ ρ ss ss
    intro g
    change _ = (χ (δ g) : k) * _
    by_cases hg : (ρ g).val.trace = 0
    · rw [hg,mul_zero]
    let V := {a : Γ | (ρ a).val.trace ≠ 0} ∩ {a | δ a = δ g}
    have ov : IsOpen V := (isOpen_ne_fun ct continuous_const).inter (od _)
    obtain ⟨N,ns⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (ov.preimage (continuous_const.mul continuous_id : Continuous fun a => g*a))
      (by simpa [V] using hg)
    obtain ⟨i,r,hi⟩ := dense N.toSubgroup (by infer_instance) N.isOpen g
    have hh : (ρ (r * γ i * r⁻¹)).val.trace ≠ 0 ∧ δ (r * γ i * r⁻¹) = δ g := by
      have hv := ns hi
      change g * (g⁻¹ * (r*γ i*r⁻¹)) ∈ V at hv
      rw [mul_inv_cancel_left] at hv
      exact hv
    rw [tr,map_mul,map_mul,map_inv,mul_comm (δ r),mul_assoc,mul_inv_cancel,mul_one] at hh
    have eq : χ (δ g) = 1 := h (Subgroup.subset_closure ⟨i,hh.2,hh.1⟩)
    rw [eq,Units.val_one,one_mul]
  have hc (c : C) : c ∈ H ↔ ∀ χ, self χ → χ c = 1 := by
    refine ⟨fun h χ hχ => (sc χ).mp hχ h,fun h => ?_⟩
    by_contra he
    have nc : (↑c : C ⧸ H) ≠ 1 := mt (QuotientGroup.eq_one_iff c).mp he
    obtain ⟨u,hu⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (C ⧸ H) k nc
    apply hu
    exact h (u.comp (QuotientGroup.mk' H)) ((sc _).mpr (by
      intro a ha
      change u (a : C ⧸ H) = 1
      rw [(QuotientGroup.eq_one_iff a).mpr ha,map_one]))
  have per (A : Module.End ℂ (G → ℂ)) (g : G) (N : ℕ) (hN : 0 < N)
      (m : ℕ) (w : G → ℂ) (e : ((A-1)^m) w = 0)
      (p : ∀ t : ℕ, (A^(t+N)) w g = (A^t) w g) :
      ∀ t : ℕ, (A^t) w g = w g := by
    induction m generalizing w with
    | zero =>
      simp at e
      simp [e]
    | succ m ih =>
      rw [pow_succ,Module.End.mul_apply] at e
      have dd := ih ((A-1) w) e (by
        intro t
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub,Pi.sub_apply,
          ← Module.End.mul_apply,← pow_succ,show t+N+1=t+1+N by omega,p])
      have lin (t : ℕ) : (A^t) w g = w g + (t : ℂ) * (((A-1) w) g) := by
        induction t with
        | zero => simp
        | succ t ht =>
          have h := dd t
          have h' : (A^(t+1)) w g - (A^t) w g = ((A-1) w) g := by
            simpa only [pow_succ,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,
              map_sub, Pi.sub_apply] using h
          rw [Nat.cast_succ];linear_combination h' + ht
      have zz : (N : ℂ) * (((A-1) w) g) = 0 := by
        have h := p 0
        rw [zero_add,lin N,pow_zero,Module.End.one_apply] at h
        exact add_left_cancel (h.trans (add_zero _).symm)
      have ze := (mul_eq_zero.mp zz).resolve_left (by exact_mod_cast hN.ne')
      intro t;rw [lin,ze,mul_zero,add_zero]
  have step (i : I) (hi : (ρ (γ i)).val.trace ≠ 0) (c) :
      seen (c*δ (γ i)) ↔ seen c := by
    let a := δ (γ i)
    let N := orderOf a
    have on : a^N = 1 := pow_orderOf_eq_one _
    have np : 0 < N := orderOf_pos _
    have zi := (hz i).mpr hi
    let A : Module.End ℂ (G → ℂ) := (z i)⁻¹ • T i
    have sh (t : ℕ) (g : G) (h : ¬ seen (q g*a^t)) : (A^t) f g = 0 := by
      induction t generalizing g with
      | zero =>
        simp only [pow_zero,mul_one] at h
        exact by simpa using (show f g = 0 by by_contra hn;exact h ⟨g,rfl,hn⟩)
      | succ t ih =>
        rw [pow_succ',Module.End.mul_apply]
        change (z i)⁻¹ * (T i ((A^t) f) g) = 0
        rw [shift i _ g (fun u hu => ih u (by rw [hu,mul_assoc,← pow_succ' a t]; exact h)),mul_zero]
    obtain ⟨m,_,hm⟩ := eig i
    have e : ((A-1)^m) f = 0 := by
      have eq : A-1 = (z i)⁻¹ • (T i - z i • 1) := by rw [smul_sub,inv_smul_smul₀ zi]
      rw [eq,smul_pow,LinearMap.smul_apply,hm,smul_zero]
    have aux (g : G) (d : ℕ) (h : ¬ seen (q g*a^d)) : f g = 0 := by
      have go (n : ℕ) (w : G → ℂ) (he : ((A-1)^n) w = 0)
          (hw : ∀ j : ℕ, (A^(d+j*N)) w g = 0) : ∀ j : ℕ, (A^j) w g = 0 := by
        induction n generalizing w with
        | zero => simp at he; simp [he]
        | succ n ih =>
          have hv : A (((A-1)^n) w) = ((A-1)^n) w := by
            rw [pow_succ',Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply] at he
            exact sub_eq_zero.mp he
          have hv' (r : ℕ) : (A^r) (((A-1)^n) w) = ((A-1)^n) w := by
            induction r with
            | zero => simp
            | succ r h => rw [pow_succ',Module.End.mul_apply,h,hv]
          have hh := ih ((A^N) w - w) (by
            have eq := (((Commute.refl A).sub_right (Commute.one_right A)).pow_left N).pow_right n
            rw [map_sub,← Module.End.mul_apply,←eq.eq,Module.End.mul_apply,hv',sub_self])
            (by
              intro j
              rw [map_sub,Pi.sub_apply,← Module.End.mul_apply,← pow_add,
                show d + j*N + N = d+(j+1)*N by rw [add_mul,one_mul,add_assoc],hw,hw,sub_self])
          have pp := per A g N np (n+1) w he (fun t => sub_eq_zero.mp (by
            simpa only [map_sub,Pi.sub_apply,pow_add,Module.End.mul_apply] using hh t))
          intro t
          exact (pp t).trans ((pp _).symm.trans (hw 0))
      have h0 := go m f e (fun j => sh _ g (by rw [pow_add,mul_comm j N,pow_mul,on,one_pow,mul_one];exact h)) 0
      simpa using h0
    constructor
    · rintro ⟨g,hg,hf⟩
      by_contra ha
      apply hf
      apply aux g (N-1)
      change q g = c*a at hg
      rw [hg,mul_assoc,←pow_succ',Nat.sub_add_cancel np,on,mul_one]
      exact ha
    rintro ⟨g,hg,hf⟩
    by_contra ha
    exact hf (aux g 1 (by rw [hg,pow_one]; exact ha))
  have p (c h : C) (hh : h ∈ H) : seen (c*h) ↔ seen c := by
    induction hh using Subgroup.closure_induction generalizing c with
    | mem a ha =>
      obtain ⟨i,rfl,hi⟩ := ha
      exact step i hi c
    | one => simp
    | mul a b _ _ ia ib => rw [← mul_assoc,ib,ia]
    | inv a _ ia => simpa using (ia (c*a⁻¹)).symm
  have eq : (∃ a ∈ D, f a ≠ 0) ↔ ∃ g, f g ≠ 0 ∧ ∀ χ, self χ → χ (q g) = 1 := by
    constructor
    · rintro ⟨a,ha,hf⟩
      exact ⟨a,hf,fun χ _ => by rw [show q a = 1 from hd ha,map_one]⟩
    rintro ⟨g,hf,hg⟩
    have h1 : seen 1 := (p 1 (q g) ((hc _).mpr hg)).mp ⟨g,(one_mul _).symm,hf⟩
    obtain ⟨u,hu,hfu⟩ := h1
    obtain ⟨l,hl,a,ha,j,hj,rfl⟩ := ker u hu
    exact ⟨a,ha,sat l hl j hj a hfu⟩
  refine ⟨hc,p,eq,fun hf hs => eq.mpr ?_⟩
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hf
  exact ⟨g,hg, fun χ hχ => by rw [hs χ hχ]; rfl⟩
