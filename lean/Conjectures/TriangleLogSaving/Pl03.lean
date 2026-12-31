import Mathlib

private lemma plOne : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide

private lemma plSep (a b c A B C : Fin 3 → ZMod 2)
    (ha : a ⬝ᵥ A = 1) (hb : b ⬝ᵥ B = 1) (hc : c ⬝ᵥ C = 1)
    (hab : a ⬝ᵥ B = 0) (hac : a ⬝ᵥ C = 0)
    (hba : b ⬝ᵥ A = 0) (hbc : b ⬝ᵥ C = 0)
    (hca : c ⬝ᵥ A = 0) (hcb : c ⬝ᵥ B = 0) :
    ∀ t, a ⬝ᵥ t = 0 → b ⬝ᵥ t = 0 → c ⬝ᵥ t = 0 → t = 0 := by
  let u (t : Fin 3 → ZMod 2) := ![a ⬝ᵥ t, b ⬝ᵥ t, c ⬝ᵥ t]
  have hs : Function.Surjective u := by
    intro t
    refine ⟨t 0 • A + t 1 • B + t 2 • C, ?_⟩
    funext i
    fin_cases i <;> simp [u,dotProduct_add,dotProduct_smul,ha,hb,hc,hab,hac,hba,hbc,hca,hcb]
  intro t e f g
  apply Finite.injective_iff_surjective.mpr hs
  simp [u,e,f,g]

open scoped Classical in
private lemma plSize {k : ℕ} (B : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (x y z : Fin k → ZMod 2) (a b : Fin 3 → ZMod 2)
    (ha : a ⬝ᵥ B y z = 1) (hb : b ⬝ᵥ B x z = 1)
    (h1 : a ⬝ᵥ B x y = 0) (_h2 : b ⬝ᵥ B x y = 0)
    (h3 : a ⬝ᵥ B x z = 0) (h4 : b ⬝ᵥ B y z = 0)
    (hs : ∀ x y, B x y = B y x) (hz : ∀ x, B x x = 0)
    (hk : ∀ t, b ⬝ᵥ B z t = 0 → a ⬝ᵥ B z t = 0 → a ⬝ᵥ B y t = 0 → B t = 0) :
    8 * Fintype.card (↥(LinearMap.ker B)) = 2^k := by
  classical
  let lift (u : Fin 3 → ZMod 2) := u 0 • x + u 1 • y + u 2 • z
  let coord (t : Fin k → ZMod 2) := ![b ⬝ᵥ B z t, a ⬝ᵥ B z t, a ⬝ᵥ B y t]
  have add (t u) : coord (t+u) = coord t + coord u := by
    funext i
    fin_cases i <;> simp [coord,dotProduct_add]
  have inv (u) : coord (lift u) = u := by
    funext i
    fin_cases i <;> simp [lift,coord,dotProduct_add,dotProduct_smul,hs z x,hs z y,hs y x,hz,ha,hb,h1,h3,h4]
  let f : (Fin 3 → ZMod 2) × ↥(LinearMap.ker B) → (Fin k → ZMod 2) := fun p => lift p.1 + p.2.val
  have val (p) : coord (f p) = p.1 := by
    have h : B p.2.val = 0 := p.2.property
    rw [show f p = lift p.1 + p.2.val from rfl, add,inv]
    have h0 : coord p.2.val = 0 := by
      funext i
      fin_cases i <;> simp [coord,hs z p.2.val,hs y p.2.val,h]
    rw [h0, add_zero]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u,r⟩ ⟨v,s⟩ e
      have e' : u = v := (val _).symm.trans ((congrArg coord e).trans (val _))
      subst v
      have er : r = s := Subtype.ext (add_left_cancel (show lift u + r.val = lift u + s.val from e))
      rw [er]
    · intro t
      have hh : coord (t + lift (coord t)) = 0 := by rw [add,inv,ZModModule.add_self]
      have hker : B (t + lift (coord t)) = 0 :=
        hk _ (congrFun hh 0) (congrFun hh 1) (congrFun hh 2)
      refine ⟨⟨coord t, ⟨_,hker⟩⟩, ?_⟩
      change lift (coord t) + (t + lift (coord t)) = t
      rw [add_left_comm, ZModModule.add_self, add_zero]
  have e := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa [Fintype.card_prod,Fintype.card_fun,ZMod.card] using e

private lemma plForce {k : ℕ} (B : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (hloc : ∀ x, ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧ ∀ y, w ⬝ᵥ B x y = 0)
    (x y z : Fin k → ZMod 2) (a b c : Fin 3 → ZMod 2)
    (base : ∀ w : Fin 3 → ZMod 2, w ⬝ᵥ B x y = 0 → w ⬝ᵥ B x z = 0 → w ⬝ᵥ B y z = 0 → w = 0)
    (ha : a ⬝ᵥ B y z = 1) (hb : b ⬝ᵥ B x z = 1) (hc : c ⬝ᵥ B x y = 1)
    (hab : a ⬝ᵥ B x z = 0) (hac : a ⬝ᵥ B x y = 0)
    (hba : b ⬝ᵥ B y z = 0) (hbc : b ⬝ᵥ B x y = 0)
    (hca : c ⬝ᵥ B y z = 0) (hcb : c ⬝ᵥ B x z = 0)
    (t : Fin k → ZMod 2) (i j l : ZMod 2)
    (htx : B t x = j • B x y + l • B x z)
    (hty : B t y = i • B x y + l • B y z)
    (htz : B t z = i • B x z + j • B y z) :
    ∀ u, (i • a + j • b + l • c) ⬝ᵥ B t u = 0 := by
  obtain ⟨w,hw,hw'⟩ := hloc t
  have Hx := hw' x
  have Hy := hw' y
  have Hz := hw' z
  rw [htx,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at Hx
  rw [hty,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at Hy
  rw [htz,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at Hz
  have dec : ∀ i j l A B C : ZMod 2, j*C+l*B=0 → i*C+l*A=0 → i*B+j*A=0 →
      ¬(C=0 ∧ B=0 ∧ A=0) → (i=0 ∧ j=0 ∧ l=0) ∨ (i=A ∧ j=B ∧ l=C) := by decide
  have ne : ¬(w ⬝ᵥ B x y = 0 ∧ w ⬝ᵥ B x z = 0 ∧ w ⬝ᵥ B y z = 0) :=
    fun h => hw (base w h.1 h.2.1 h.2.2)
  rcases dec i j l _ _ _ Hx Hy Hz ne with ⟨rfl,rfl,rfl⟩|⟨hi,hj,hl⟩
  · simp
  · have e : i • a + j • b + l • c = w := by
      apply sub_eq_zero.mp
      apply base <;> simp [sub_dotProduct,add_dotProduct,smul_dotProduct,ha,hb,hc,hab,hac,hba,hbc,hca,hcb,hi,hj,hl]
    rw [e]
    exact hw'

private theorem triPair {k : ℕ} (B : (Fin k → ZMod 2) →ₗ[ZMod 2]
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (hsym : ∀ x y, B x y = B y x)
    (hspan : ∀ w : Fin 3 → ZMod 2, w ≠ 0 → ∃ x y, w ⬝ᵥ B x y ≠ 0) :
    ∃ x y z, B x y ≠ 0 ∧ B x z ≠ 0 ∧ B x y ≠ B x z := by
  let e : Fin 3 → ZMod 2 := Pi.single 0 1
  have he : e ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e] at this
  obtain ⟨x,y,hxy⟩ := hspan e he
  have ha : B x y ≠ 0 := by intro h; simp [h] at hxy
  let w : Fin 3 → ZMod 2 := Pi.single 0 (B x y 1) - Pi.single 1 (B x y 0)
  have hw : w ≠ 0 := by
    intro h
    have hv := congrFun h 1
    simp [w] at hv
    simp [e, single_dotProduct,hv] at hxy
  have hw0 : w ⬝ᵥ B x y = 0 := by
    simp [w,sub_dotProduct,single_dotProduct,mul_comm]
  obtain ⟨u,v,huv⟩ := hspan w hw
  have hb : B u v ≠ 0 := by intro h; simp [h] at huv
  have hab : B x y ≠ B u v := by intro h; rw [h] at hw0; contradiction
  by_contra! h
  have h₁ : B x v = 0 := by
    by_contra hn
    apply hab
    rw [h x y v ha hn,hsym x v,hsym u v]
    exact h v x u (by rwa [hsym]) (by rwa [hsym])
  have h₂ : B u y = 0 := by
    by_contra hn
    apply hab
    rw [h u v y hb hn,hsym x y,hsym u y]
    exact h y x u (by rwa [hsym]) (by rwa [hsym])
  have ht := h (x+u) y v
  simp only [map_add,LinearMap.add_apply,h₁,h₂,add_zero,zero_add] at ht
  exact hab (ht ha hb)

private theorem triComplete {k : ℕ} (B : (Fin k → ZMod 2) →ₗ[ZMod 2]
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (x u v : Fin k → ZMod 2) (hu : B x u ≠ 0) (hv : B x v ≠ 0)
    (huv : B x u ≠ B x v) (w : Fin 3 → ZMod 2)
    (hw : ∃ y z, w ⬝ᵥ B y z ≠ 0) :
    ∃ y z, B x y ≠ 0 ∧ B x z ≠ 0 ∧ B x y ≠ B x z ∧ w ⬝ᵥ B y z ≠ 0 := by
  by_contra! h
  have hrow (y) (hy : B x y ≠ 0) (z) : w ⬝ᵥ B y z = 0 := by
    obtain ⟨r,hr,hr'⟩ : ∃ r, B x r ≠ 0 ∧ B x y ≠ B x r := by
      by_cases h' : B x y = B x u
      · exact ⟨v,hv,h' ▸ huv⟩
      exact ⟨u,hu,h'⟩
    have hz := h y r hy hr hr'
    by_cases h₁ : B x z = 0
    · have hh := h y (z+r) hy (by rwa [map_add,h₁,zero_add]) (by rwa [map_add,h₁,zero_add])
      rwa [map_add,dotProduct_add,hz,add_zero] at hh
    by_cases h₂ : B x y = B x z
    · have hh := h y (z-r) hy (by rw [map_sub,← h₂]; exact sub_ne_zero.mpr hr')
        (by rw [map_sub,← h₂]; exact fun he => hr (sub_eq_self.mp he.symm))
      rwa [map_sub,dotProduct_sub,hz,sub_zero] at hh
    exact h y z hy h₁ h₂
  obtain ⟨y,z,hn⟩ := hw
  apply hn
  by_cases hy : B x y = 0
  · have hh := hrow (y+u) (by rwa [map_add,hy,zero_add]) z
    rwa [map_add, LinearMap.add_apply, dotProduct_add, hrow u hu z, add_zero] at hh
  exact hrow y hy z

private theorem triRank (a b c t : Fin 3 → ZMod 2) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hta : t ⬝ᵥ a = 0) (htb : t ⬝ᵥ b = 0) (htc : t ⬝ᵥ c ≠ 0) :
    ∀ w : Fin 3 → ZMod 2, w ⬝ᵥ a = 0 → w ⬝ᵥ b = 0 → w ⬝ᵥ c = 0 → w = 0 := by
  let F : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) := {
    toFun := fun v => v 0 • a + v 1 • b + v 2 • c
    map_add' := by intros; simp only [Pi.add_apply, add_smul]; abel
    map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_add, smul_assoc] }
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    change v 0 • a + v 1 • b + v 2 • c = 0 at hv
    have e := congrArg (fun u => t ⬝ᵥ u) hv
    simp [dotProduct_add, dotProduct_smul,hta,htb,htc] at e
    rw [e,zero_smul,add_zero] at hv
    have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    have h0 : v 0 = 0 := by
      rcases h2 (v 0) with h|h
      · exact h
      rw [h,one_smul] at hv
      rcases h2 (v 1) with h'|h'
      · rw [h',zero_smul,add_zero] at hv
        contradiction
      rw [h',one_smul] at hv
      have hneg : -b = b := by
        funext i
        exact (show ∀ r : ZMod 2, -r = r by decide) (b i)
      exact False.elim (hab ((eq_neg_of_add_eq_zero_left hv).trans hneg))
    rw [h0,zero_smul,zero_add] at hv
    have h1 := (smul_eq_zero.mp hv).resolve_right hb
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact e
  have hs := ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hi,rfl⟩).2
  intro w hwa hwb hwc
  funext i
  obtain ⟨v,hv⟩ := hs (Pi.single i 1)
  have hz : w ⬝ᵥ F v = 0 := by
    change w ⬝ᵥ (v 0 • a + v 1 • b + v 2 • c) = 0
    simp [dotProduct_add,dotProduct_smul,hwa,hwb,hwc]
  rw [hv,dotProduct_single_one] at hz
  exact hz

private theorem triBase (k : ℕ) (B : (Fin k → ZMod 2) →ₗ[ZMod 2]
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (_hself : ∀ x, B x x = 0) (hsym : ∀ x y, B x y = B y x)
    (hspan : ∀ w : Fin 3 → ZMod 2, w ≠ 0 → ∃ x y, w ⬝ᵥ B x y ≠ 0)
    (hloc : ∀ x, ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧ ∀ y, w ⬝ᵥ B x y = 0) :
    ∃ x y z, ∀ w : Fin 3 → ZMod 2, w ⬝ᵥ B x y = 0 → w ⬝ᵥ B x z = 0 →
      w ⬝ᵥ B y z = 0 → w = 0 := by
  obtain ⟨x,u,v,hu,hv,huv⟩ := triPair B hsym hspan
  obtain ⟨t,ht,ht'⟩ := hloc x
  obtain ⟨y,z,hy,hz,hyz,hn⟩ := triComplete B x u v hu hv huv t (hspan t ht)
  exact ⟨x,y,z,triRank _ _ _ t hy hz hyz (ht' y) (ht' z) hn⟩

open scoped Classical in
private theorem triRev (k : ℕ)
    (B : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (hself : ∀ x, B x x = 0) (hsym : ∀ x y, B x y = B y x)
    (hc : 8 * Fintype.card (↥(LinearMap.ker B)) = 2^k) :
    ∀ x, ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧ ∀ y, w ⬝ᵥ B x y = 0 := by
  classical
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    show (8 : ℕ) = 2^3 by decide, ← pow_add] at hc
  have hdim := (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))) hc
  intro x
  have hr : LinearMap.range (B x) < ⊤ := by
    by_cases hx : x ∈ LinearMap.ker B
    · rw [LinearMap.mem_ker.mp hx, LinearMap.range_zero]
      exact bot_lt_top
    have hs : LinearMap.ker B < LinearMap.ker (B x) := by
      refine lt_of_le_not_ge (fun y hy => LinearMap.mem_ker.mpr ?_) (fun h => hx ?_)
      · rw [hsym, LinearMap.mem_ker.mp hy, LinearMap.zero_apply]
      · exact h (LinearMap.mem_ker.mpr (hself x))
    have hlt := Submodule.finrank_lt_finrank_of_lt hs
    have ht := (B x).finrank_range_add_finrank_ker
    apply lt_top_iff_ne_top.mpr
    intro ha
    rw [ha, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at ht
    omega
  obtain ⟨g, hg, hkg⟩ := Submodule.exists_le_ker_of_lt_top _ hr
  let b := Pi.basisFun (ZMod 2) (Fin 3)
  let w : Fin 3 → ZMod 2 := fun i => g (b i)
  have hw (u : Fin 3 → ZMod 2) : w ⬝ᵥ u = g u := by
    have hu := congrArg g (b.sum_repr u)
    simp only [b, Pi.basisFun_repr, map_sum, map_smul, smul_eq_mul] at hu
    rw [dotProduct_comm]
    exact hu
  refine ⟨w, ?_, fun y => (hw _).trans (LinearMap.mem_ker.mp (hkg ⟨y, rfl⟩))⟩
  intro h
  apply hg
  apply LinearMap.ext
  intro u
  rw [← hw, h, zero_dotProduct, LinearMap.zero_apply]

open scoped Classical in
private theorem triForward (k : ℕ) (B : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
    (hself : ∀ x, B x x = 0) (hsym : ∀ x y, B x y = B y x)
    (hspan : ∀ w : Fin 3 → ZMod 2, w ≠ 0 → ∃ x y, w ⬝ᵥ B x y ≠ 0)
    (hloc : ∀ x, ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧ ∀ y, w ⬝ᵥ B x y = 0) :
    8 * Fintype.card (↥(LinearMap.ker B)) = 2^k := by
  classical
  obtain ⟨x,y,z,H⟩ := triBase k B hself hsym hspan hloc
  obtain ⟨a,na,fa⟩ := hloc x
  obtain ⟨b,nb,fb⟩ := hloc y
  obtain ⟨c,nc,fc⟩ := hloc z
  have fby : b ⬝ᵥ B x y = 0 := by rw [hsym]; exact fb x
  have fcx : c ⬝ᵥ B x z = 0 := by rw [hsym]; exact fc x
  have fcy : c ⬝ᵥ B y z = 0 := by rw [hsym]; exact fc y
  have ha : a ⬝ᵥ B y z = 1 := plOne _ fun e => na (H _ (fa y) (fa z) e)
  have hb : b ⬝ᵥ B x z = 1 := plOne _ fun e => nb (H _ fby e (fb z))
  have hc : c ⬝ᵥ B x y = 1 := plOne _ fun e => nc (H _ e fcx fcy)
  have sep := plSep a b c (B y z) (B x z) (B x y) ha hb hc (fa z) (fa y) (fb z) fby fcy fcx
  have force := plForce B hloc x y z a b c H ha hb hc (fa z) (fa y) (fb z) fby fcy fcx
  apply plSize B x y z a b ha hb (fa y) fby (fa z) (fb z) hsym hself
  intro t e1 e2 e3
  have hxy := force (x+y) 1 1 0 (by simp [hself,hsym y x]) (by simp [hself]) (by simp) t
  have hxz := force (x+z) 1 0 1 (by simp [hself,hsym z x]) (by simp [hsym z y]) (by simp [hself]) t
  have hyz := force (y+z) 0 1 1 (by simp [hsym y x, hsym z x]) (by simp [hself,hsym z y]) (by simp [hself]) t
  simp only [one_smul,zero_smul,zero_add,add_zero,map_add,LinearMap.add_apply,add_dotProduct,
    dotProduct_add,fa,fb,fc,e1,e2,e3] at hxy hxz hyz
  have tx : B t x = 0 := by rw [hsym]; exact sep _ (fa t) hxy hxz
  have ty : B t y = 0 := by rw [hsym]; exact sep _ e3 (fb t) hyz
  have tz : B t z = 0 := by rw [hsym]; exact sep _ e2 e1 (fc t)
  apply LinearMap.ext
  intro u
  change B t u = 0
  apply sep
  · have h := force (x+t) 1 0 0 (by simp [hself,tx]) (by simp [ty]) (by simp [tz]) u
    simpa [dotProduct_add,fa] using h
  · have h := force (y+t) 0 1 0 (by simp [tx,hsym y x]) (by simp [ty,hself]) (by simp [tz]) u
    simpa [dotProduct_add,fb] using h
  · have h := force (z+t) 0 0 1 (by simp [tx,hsym z x]) (by simp [ty,hsym z y]) (by simp [tz,hself]) u
    simpa [dotProduct_add,fc] using h

theorem Conjectures.TriangleLogSaving.Pl03 : (open scoped Classical in
∀ k : ℕ, 3 ≤ k →
let V := Fin k → ZMod 2
let W := Fin 3 → ZMod 2
∀ B : Fin 3 → Fin k → Fin k → ZMod 2,
  (∀ a i, B a i i = 0) →
  (∀ a i j, B a i j = B a j i) →
  (∀ w : W, w ≠ 0 → ∃ i j, (∑ a : Fin 3, w a * B a i j) ≠ 0) →
  let f := fun (x : V) (a : Fin 3) (i : Fin k) => ∑ j : Fin k, B a i j * x j
  let Z := (Finset.univ : Finset V).filter fun x => ∀ a i, f x a i = 0
  (∀ x : V, ∃ w : W, w ≠ 0 ∧ ∀ i, (∑ a : Fin 3, w a * f x a i) = 0) ↔
    8 * Z.card = 2^k) := by
  classical
  intro k _ V W B hdiag hs hb f Z
  let M := fun a => Matrix.of (B a)
  let C : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W :=
    LinearMap.mk₂ (ZMod 2) (fun x y a => y ⬝ᵥ (M a).mulVec x)
      (by intro x x' y; funext a; exact (congrArg (dotProduct y) (Matrix.mulVec_add _ _ _)).trans (dotProduct_add _ _ _))
      (by intro t x y; funext a; exact (congrArg (dotProduct y) (Matrix.mulVec_smul _ _ _)).trans (dotProduct_smul _ _ _))
      (by intro x y y'; funext a; exact add_dotProduct _ _ _)
      (by intro t x y; funext a; exact smul_dotProduct _ _ _)
  let e := Pi.basisFun (ZMod 2) (Fin k)
  have hC (x : V) (i : Fin k) (a : Fin 3) : C x (e i) a = f x a i := by
    rw [show e i = Pi.single i 1 from Pi.basisFun_apply _ _ _]
    change Pi.single i 1 ⬝ᵥ (M a).mulVec x = _
    rw [single_dotProduct, one_mul]
    rfl
  have hB (i j : Fin k) (a : Fin 3) : C (e j) (e i) a = B a i j := by
    rw [hC, show e j = Pi.single j 1 from Pi.basisFun_apply _ _ _]
    change B a i ⬝ᵥ Pi.single j 1 = _
    rw [dotProduct_single, mul_one]
  have hsym (x y : V) : C x y = C y x := by
    funext a
    change (∑ i, y i * ∑ j, B a i j * x j) = ∑ i, x i * ∑ j, B a i j * y j
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs a j i]
    ring
  have hself (x : V) : C x x = 0 := by
    have hx : x ∈ Submodule.span (ZMod 2) (Set.range e) := by rw [e.span_eq]; trivial
    refine Submodule.span_induction (p := fun t _ => C t t = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact funext fun a => (hB i i a).trans (hdiag a i)
    · exact map_zero _
    · intro u v _ _ hu hv
      rw [map_add C, LinearMap.add_apply, map_add, map_add, hu, hv, zero_add, add_zero, hsym u v]
      exact funext fun a => CharTwo.add_self_eq_zero _
    · intro r y _ hy
      rw [map_smul C, LinearMap.smul_apply, map_smul, hy, smul_zero, smul_zero]
  have hspan (w : W) (hw : w ≠ 0) : ∃ x y, w ⬝ᵥ C x y ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hb w hw
    exact ⟨e j, e i, by simpa only [dotProduct, hB] using hij⟩
  have hcard : Z.card = Fintype.card (↥(LinearMap.ker C)) := by
    have hz : Z = Finset.univ.filter (fun x => x ∈ LinearMap.ker C) := by
      ext x
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
      constructor
      · intro h
        apply e.ext
        intro i
        exact funext fun a => (hC x i a).trans (h a i)
      · intro h a i
        rw [← hC, h]
        rfl
    rw [hz, Fintype.card_subtype]
  rw [hcard]
  constructor
  · intro hl
    apply triForward k C hself hsym hspan
    intro x
    obtain ⟨w, hw, h⟩ := hl x
    refine ⟨w, hw, ?_⟩
    intro y
    have hy : y ∈ Submodule.span (ZMod 2) (Set.range e) := by rw [e.span_eq]; trivial
    refine Submodule.span_induction (p := fun t _ => w ⬝ᵥ C x t = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      simpa only [dotProduct, hC] using h i
    · simp
    · intro u v _ _ hu hv
      rw [map_add, dotProduct_add, hu, hv, add_zero]
    · intro r v _ hv
      rw [map_smul, dotProduct_smul, hv, smul_zero]
  · intro hc x
    obtain ⟨w, hw, h⟩ := triRev k C hself hsym hc x
    exact ⟨w, hw, fun i => by simpa only [dotProduct, hC] using h (e i)⟩