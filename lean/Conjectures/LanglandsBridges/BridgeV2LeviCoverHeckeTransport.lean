import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV2LeviCoverHeckeTransport : (by
  classical
  exact
    ∀ (I E H A : Type) [Fintype I] [Group E] [Group H] [CommGroup A]
      (G : I → Type) [∀ i, Group (G i)]
      (K : Subgroup E) (J : Subgroup H) (D : ∀ i, Subgroup (G i))
      (π : E →* H) (p : E →* (∀ i, G i)) (deg : E →* A) (g : E),
    K.map π = J → (∀ k ∈ K, ∀ i, p k i ∈ D i) → K ≤ deg.ker →
    (∀ x, deg x = 1 → π x ∈ J → x ∈ K) →
    (∀ x, deg x = 1 → (∀ i, p x i ∈ D i) → x ∈ K) →
    (∀ l : ∀ i, G i, (∀ i, l i ∈ D i) →
      ∃ k ∈ K, ∀ i, (p g i)⁻¹ * ((p k i)⁻¹ * l i) * p g i ∈ D i) →
    ∀ (n : I → ℕ) (r : ∀ i, Fin (n i) → G i)
      (m : ℕ) (s : Fin m → H),
    (∀ i x, x ∈ DoubleCoset.doubleCoset (p g i) (D i) (D i) ↔
      ∃ j, (r i j)⁻¹*x ∈ D i) →
    (∀ i j k, (r i j)⁻¹*r i k ∈ D i → j = k) →
    (∀ x, x ∈ DoubleCoset.doubleCoset (π g) J J ↔ ∃ j, (s j)⁻¹*x ∈ J) →
    (∀ j k, (s j)⁻¹*s k ∈ J → j = k) →
    ∃ (e : (∀ i, Fin (n i)) ≃ Fin m) (t : (∀ i, Fin (n i)) → E),
      (∀ j, t j ∈ DoubleCoset.doubleCoset g K K ∧ deg (t j) = deg g) ∧
      (∀ j i, (r i (j i))⁻¹ * p (t j) i ∈ D i) ∧
      (∀ j, (s (e j))⁻¹ * π (t j) ∈ J) ∧
      (∀ x, x ∈ DoubleCoset.doubleCoset g K K ↔ ∃ j, (t j)⁻¹*x ∈ K) ∧
      (∀ j k, (t j)⁻¹*t k ∈ K → j = k) ∧
      ∀ (f : H → ℂ), (∀ a ∈ J, ∀ x, f (x*a) = f x) →
        ∀ x, ∑ j, f (x * π (t j)) = ∑ j, f (x * s j)) := by
  classical
  intro I E H A _ _ _ _ G _ K J D π p deg g hj hp hk hπ hdet h n r m s hr hur hs hus
  have sym {M : Type} [Group M] {B : Subgroup M} {x y : M} (e : x⁻¹*y ∈ B) : y⁻¹*x ∈ B := by
    simpa using B.inv_mem e
  have tr {M : Type} [Group M] {B : Subgroup M} {x y z : M}
      (a : x⁻¹*y ∈ B) (b : y⁻¹*z ∈ B) : x⁻¹*z ∈ B := by
    simpa [mul_assoc] using B.mul_mem a b
  have jp (k) (e : k ∈ K) : π k ∈ J := hj ▸ (show π k ∈ K.map π from ⟨k,e,rfl⟩)
  have lift (j : ∀ i, Fin (n i)) : ∃ x ∈ DoubleCoset.doubleCoset g K K,
      ∀ i, (r i (j i))⁻¹ * p x i ∈ D i := by
    choose l hl v hv he using fun i => DoubleCoset.mem_doubleCoset.mp
      ((hr i (r i (j i))).mpr ⟨j i,by simp⟩)
    obtain ⟨k,hk',hc⟩ := h l hl
    refine ⟨k*g,DoubleCoset.mem_doubleCoset.mpr ⟨k,hk',1,K.one_mem,by simp⟩,?_⟩
    intro i
    apply sym
    rw [he,map_mul,Pi.mul_apply,mul_inv_rev]
    simpa only [mul_assoc] using (D i).mul_mem (hc i) (hv i)
  choose t ht ht' using lift
  have degc (x) (hx : x ∈ DoubleCoset.doubleCoset g K K) : deg x = deg g := by
    obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
    simp only [map_mul,show deg a = 1 from hk ha,show deg b = 1 from hk hb,one_mul,mul_one]
  have cover (x) : x ∈ DoubleCoset.doubleCoset g K K ↔ ∃ j, (t j)⁻¹*x ∈ K := by
    constructor
    · intro hx
      obtain ⟨a,ha,b,hb,e⟩ := DoubleCoset.mem_doubleCoset.mp hx
      choose j h' using fun i => (hr i (p x i)).mp (DoubleCoset.mem_doubleCoset.mpr
        ⟨p a i,hp a ha i,p b i,hp b hb i,by simp [e]⟩)
      refine ⟨j,hdet _ (by rw [map_mul,map_inv,degc _ (ht j),degc x hx,inv_mul_cancel]) ?_⟩
      intro i
      rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply]
      exact tr (sym (ht' j i)) (h' i)
    · rintro ⟨j,hj⟩
      obtain ⟨a,ha,b,hb,e⟩ := DoubleCoset.mem_doubleCoset.mp (ht j)
      apply DoubleCoset.mem_doubleCoset.mpr
      refine ⟨a,ha,_,K.mul_mem hb hj,?_⟩
      rw [← mul_assoc,← e,mul_inv_cancel_left]
  have uniq (j k) (e : (t j)⁻¹*t k ∈ K) : j = k := by
    funext i
    apply hur i
    have h' := hp _ e i
    rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply] at h'
    exact tr (tr (ht' j i) h') (sym (ht' k i))
  have ex (j) : ∃ l, (s l)⁻¹ * π (t j) ∈ J := by
    apply (hs _).mp
    obtain ⟨a,ha,b,hb,e⟩ := DoubleCoset.mem_doubleCoset.mp (ht j)
    exact DoubleCoset.mem_doubleCoset.mpr ⟨_,jp a ha,_,jp b hb,by simp [e]⟩
  choose e he using ex
  have bij : Function.Bijective e := by
    constructor
    · intro j k ee
      apply uniq
      apply hπ
      · rw [map_mul,map_inv,degc _ (ht j),degc _ (ht k),inv_mul_cancel]
      · rw [map_mul,map_inv]
        exact tr (sym (he j)) (by rw [ee];exact he k)
    · intro l
      obtain ⟨a,ha,b,hb,eq⟩ := DoubleCoset.mem_doubleCoset.mp ((hs (s l)).mpr ⟨l,by simp⟩)
      rw [← hj] at ha hb
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨b,hb,rfl⟩ := hb
      obtain ⟨j,hj⟩ := (cover _).mp (DoubleCoset.mem_doubleCoset.mpr ⟨a,ha,b,hb,rfl⟩)
      refine ⟨j,hus _ _ (tr (he j) ?_)⟩
      simpa [eq] using jp _ hj
  refine ⟨Equiv.ofBijective e bij,t,fun j => ⟨ht j,degc _ (ht j)⟩,ht',he,cover,uniq,?_⟩
  intro f hf x
  refine Fintype.sum_equiv (Equiv.ofBijective e bij) _ _ fun j => ?_
  simpa [mul_assoc] using hf _ (he j) (x*s (e j))
