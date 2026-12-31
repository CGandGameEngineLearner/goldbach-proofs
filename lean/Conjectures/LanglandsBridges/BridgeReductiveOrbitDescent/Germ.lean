import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.PD

noncomputable section
namespace ODesc
open MvPolynomial

private theorem g_det {R : Type} [CommRing R] [IsNoetherianRing R]
    (I J m : Ideal R) (hi : I ≤ J) (h : ∀ n : ℕ, J ≤ I ⊔ m ^ n) :
    ∃ p : R, p - 1 ∈ m ∧ ∀ f ∈ J, p * f ∈ I := by
  obtain ⟨n, hn⟩ := m.exists_pow_inf_eq_pow_smul J
  have ha := hn (n + 1) (by omega)
  change m ^ (n+1) * ⊤ ⊓ J = m ^ (n+1-n) * (m ^ n * ⊤ ⊓ J) at ha
  rw [Ideal.mul_top, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at ha
  have hj : J ≤ I ⊔ m • J := by
    intro f hf
    obtain ⟨a, ha', b, hb, rfl⟩ := Submodule.mem_sup.mp (h (n+1) hf)
    have hbj : b ∈ J := by simpa using J.sub_mem hf (hi ha')
    have hc : b ∈ m ^ (n+1) ⊓ J := ⟨hb, hbj⟩
    rw [ha] at hc
    exact Submodule.mem_sup.mpr ⟨a, ha', b, (Ideal.mul_mono (le_refl m) inf_le_right) hc, rfl⟩
  obtain ⟨p, hp, hp'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian J) le_rfl hj
  exact ⟨p, hp, fun f hf => hp' (Submodule.smul_mem_pointwise_smul f p J hf)⟩

variable {k σ : Type} [Field k] [Fintype σ]

private def gE (x : σ → k) (W : σ → σ → MvPolynomial σ k)
    (f : MvPolynomial σ k) := ∑ i, (X i - C (x i)) * D (W i) f

private theorem g_pow (x : σ → k) (W : σ → σ → MvPolynomial σ k)
    (I m : Ideal (MvPolynomial σ k)) (hz : ∀ i, X i - C (x i) ∈ m)
    (hE : ∀ f ∈ m, gE x W f - f ∈ I ⊔ m ^ 2)
    (n : ℕ) (f : MvPolynomial σ k) (hf : f ∈ m ^ n) :
    gE x W f - (n : MvPolynomial σ k) * f ∈ I ⊔ m ^ (n+1) := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_one]
    apply (show m ≤ I ⊔ m from le_sup_right)
    exact m.sum_mem fun i _ => m.mul_mem_right _ (hz i)
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      have h1 := Ideal.mul_mem_mul (ih a ha) hb
      have h2 := Ideal.mul_mem_mul ha (hE b hb)
      rw [Ideal.sup_mul, ← pow_succ] at h1
      rw [Ideal.mul_sup, ← pow_add] at h2
      have he : gE x W (a*b) = gE x W a*b + a*gE x W b := by
        simp only [gE, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [D_mul]; ring
      rw [he, Nat.cast_succ]
      have l1 : I*m ⊔ m^(n+1+1) ≤ I ⊔ m^(n+1+1) := sup_le_sup Ideal.mul_le_left le_rfl
      have l2 : m^n*I ⊔ m^(n+2) ≤ I ⊔ m^(n+2) := sup_le_sup Ideal.mul_le_right le_rfl
      convert add_mem (l1 h1) (l2 h2) using 1
      ring
    · intro a b ha hb
      have he : gE x W (a+b) = gE x W a + gE x W b := by
        simp only [gE, map_add, mul_add, Finset.sum_add_distrib]
      rw [he, mul_add, add_sub_add_comm]
      exact add_mem ha hb

omit [Fintype σ] in
private theorem g_scale (x : σ → k) (φ : MvPolynomial σ k →ₗ[k] k)
    (hk : ∀ a b, eval x a = 0 → eval x b = 0 → φ (a*b) = 0)
    (a b : MvPolynomial σ k) (ha : eval x a = 0) :
    φ (a*b) = eval x b * φ a := by
  have hp := hk a (b - C (eval x b)) ha (by simp)
  rw [mul_sub, map_sub, sub_eq_zero, mul_comm a (C _), ← smul_eq_C_mul, map_smul] at hp
  exact hp

private theorem g_taylor (x : σ → k) (φ : MvPolynomial σ k →ₗ[k] k)
    (hk : ∀ a b, eval x a = 0 → eval x b = 0 → φ (a*b) = 0)
    (p : MvPolynomial σ k) :
    φ (p - C (eval x p)) = pd p x (fun i => φ (X i - C (x i))) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pd_C]
  | add p q hp hq =>
    rw [pd_add, map_add, map_add, add_sub_add_comm, map_add, hp, hq]
  | mul_X p i hp =>
    rw [pd_mul, pd_X, map_mul, eval_X, map_mul,
      show p * X i - C (eval x p) * C (x i) =
        (p - C (eval x p)) * X i + (X i - C (x i)) * C (eval x p) by ring,
      map_add, g_scale x φ hk _ _ (by simp), g_scale x φ hk _ _ (by simp),
      eval_X, eval_C, hp, mul_comm (x i)]

private theorem g_lift [DecidableEq σ] (S T : Set (σ → k)) (x : σ → k)
    (h : ∀ v, Tang S x v → ∃ w : σ → MvPolynomial σ k,
      (∀ i, eval x (w i) = v i) ∧ (∀ y ∈ T, Tang T y (fun i => eval y (w i)))) :
    ∃ W : σ → σ → MvPolynomial σ k,
      (∀ i f, Van T f → Van T (D (W i) f)) ∧
      ∀ v, Tang S x v → ∀ f : MvPolynomial σ k,
        ∑ i, eval x (D (W i) f) * v i = pd f x v := by
  let V : Submodule k (σ → k) :=
    { carrier := {v | Tang S x v}
      zero_mem' := by intro p _; simp [pd], add_mem' := by
        intro v w hv hw p hp
        simpa [pd, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) (hv p hp) (hw p hp)
      smul_mem' := by
        intro c v hv p hp
        simpa [pd, Finset.mul_sum, mul_left_comm, mul_assoc] using congrArg (c * ·) (hv p hp) }
  obtain ⟨P,hP⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let R := V.subtype.comp P
  let e : σ → σ → k := fun i => Pi.single i 1
  choose W hw ht using fun i => h (R (e i)) (P (e i)).property
  refine ⟨W, ?_, ?_⟩
  · intro i f hf y hy
    rw [eval_D]
    exact ht i y hy f hf
  intro v hv f
  have hsum : ∑ i, v i • e i = v := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hfix : R v = v := by
    have hp := LinearMap.congr_fun hP (⟨v,hv⟩ : V)
    exact congrArg V.subtype hp
  have hr : ∑ i, v i • R (e i) = v := by simpa only [map_sum, map_smul, hfix] using congrArg R hsum
  simp only [eval_D, hw, pd, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← congrFun hr j, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

private theorem g_first (S : Set (σ → k)) (x : σ → k)
    (I m : Ideal (MvPolynomial σ k)) (hc : Zcl S x)
    (hi : ∀ p, Van S p → p ∈ I)
    (hm : ∀ p, p ∈ m ↔ eval x p = 0)
    (W : σ → σ → MvPolynomial σ k)
    (hw : ∀ v, Tang S x v → ∀ f : MvPolynomial σ k,
        ∑ i, eval x (D (W i) f) * v i = pd f x v) :
    ∀ f ∈ m, gE x W f - f ∈ I ⊔ m ^ 2 := by
  intro f hf
  let N := I ⊔ m ^ 2
  by_contra hn
  obtain ⟨φ, hne, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := N.restrictScalars k) hn inferInstance
  have kill : ∀ a ∈ N, φ a = 0 := by
    intro a ha
    have hz : φ a ∈ (N.restrictScalars k).map φ := Submodule.mem_map_of_mem ha
    rwa [hφ, Submodule.mem_bot] at hz
  have hk : ∀ a b, eval x a = 0 → eval x b = 0 → φ (a*b) = 0 := by
    intro a b ha hb
    apply kill
    apply (show m^2 ≤ N from le_sup_right)
    rw [pow_two]
    exact Ideal.mul_mem_mul ((hm a).mpr ha) ((hm b).mpr hb)
  let v := fun i => φ (X i - C (x i))
  have hv : Tang S x v := by
    intro p hp
    change pd p x (fun i => φ (X i - C (x i))) = 0
    rw [← g_taylor x φ hk, hc p hp, map_zero, sub_zero]
    exact kill p ((show I ≤ N from le_sup_left) (hi p hp))
  apply hne
  rw [map_sub, sub_eq_zero, gE, map_sum]
  calc
    _ = ∑ i, eval x (D (W i) f) * v i := Finset.sum_congr rfl fun i _ =>
      g_scale x φ hk _ _ (by simp)
    _ = pd f x v := hw v hv f
    _ = φ f := by simpa only [map_zero, sub_zero, (hm f).mp hf] using (g_taylor x φ hk f).symm

private def gIdeal (S : Set (σ → k)) : Ideal (MvPolynomial σ k) := {
  carrier := {f | Van S f}, add_mem' := by
    intro f g hf hg y hy
    rw [map_add, hf y hy, hg y hy, add_zero]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro a f hf y hy
    rw [smul_eq_mul, map_mul, hf y hy, mul_zero] }

private theorem g_all [CharZero k] (x : σ → k) (T : Set (σ → k))
    (I m : Ideal (MvPolynomial σ k)) (hi : I ≤ gIdeal T)
    (hm : gIdeal T ≤ m) (hz : ∀ i, X i - C (x i) ∈ m)
    (W : σ → σ → MvPolynomial σ k)
    (hw : ∀ i f, Van T f → Van T (D (W i) f))
    (hE : ∀ f ∈ m, gE x W f - f ∈ I ⊔ m ^ 2) :
    ∀ n : ℕ, gIdeal T ≤ I ⊔ m ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simpa using hm.trans (show m ≤ I ⊔ m from le_sup_right)
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (ih hf)
    have hbt : b ∈ gIdeal T := by simpa using (gIdeal T).sub_mem hf (hi ha)
    let N := I ⊔ m ^ (n+1)
    have hl : I ≤ N := le_sup_left
    have hge : gE x W b ∈ N := by
      apply N.sum_mem
      intro i _
      have hp := Ideal.mul_mem_mul (ih (show D (W i) b ∈ gIdeal T from hw i b hbt)) (hz i)
      rw [Ideal.sup_mul, ← pow_succ, mul_comm (D _ _)] at hp
      exact (show I*m ⊔ m^(n+1) ≤ N from sup_le_sup Ideal.mul_le_left le_rfl) hp
    have hnb : (n : MvPolynomial σ k) * b ∈ N := by
      simpa using N.sub_mem hge (g_pow x W I m hz hE n b hb)
    apply N.add_mem (hl ha)
    have hunit : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hh := N.mul_mem_left (C (n : k)⁻¹) hnb
    rwa [← mul_assoc, ← map_natCast C, ← map_mul, inv_mul_cancel₀ hunit, map_one, one_mul] at hh

theorem germ {k σ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype σ] [DecidableEq σ]
    (S T : Set (σ → k)) (x : σ → k) (hx : x ∈ T) (hc : Zcl S x)
    (h : ∀ v, Tang (S ∪ T) x v → ∃ w : σ → MvPolynomial σ k,
      (∀ i, eval x (w i) = v i) ∧ (∀ y ∈ T, Tang T y (fun i => eval y (w i)))) :
    ∃ p : MvPolynomial σ k, eval x p ≠ 0 ∧ ∀ y ∈ S, eval y p ≠ 0 → Zcl T y := by
  let m := RingHom.ker (eval x)
  let I := gIdeal (S ∪ T)
  have hi : I ≤ gIdeal T := fun _ hf y hy => hf y (.inr hy)
  have hm : gIdeal T ≤ m := fun _ hf => hf x hx
  have hz : ∀ i, X i - C (x i) ∈ m := fun i => by
    change eval x _ = 0
    simp
  have hc' : Zcl (S ∪ T) x := fun p hp => hc p fun y hy => hp y (.inl hy)
  obtain ⟨W,hw,hv⟩ := g_lift (S ∪ T) T x h
  have hE := g_first (S ∪ T) x I m hc' (fun _ hp => hp) (fun _ => Iff.rfl) W hv
  obtain ⟨p,hp,hf⟩ := g_det I (gIdeal T) m hi (g_all x T I m hi hm hz W hw hE)
  change eval x (p - 1) = 0 at hp
  rw [map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p, by rw [hp]; exact one_ne_zero, ?_⟩
  intro y hy hpy f hft
  have he := hf f hft y (.inl hy)
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hpy

end ODesc
