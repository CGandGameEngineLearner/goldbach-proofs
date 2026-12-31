import Mathlib
import Conjectures.Liuxiv.ExcursionFitting


namespace L424

lemma av : (∀ (G X I : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
  (w : X → ℝ) (f : X → ℂ) (T : I → Module.End ℂ (X → ℂ)) (χ : I → ℂ),
  let fixed := fun h : X → ℂ => ∀ (g : G) (x : X), h (g • x) = h x
  let F := fun x : X => (∑ g : G, f (g • x)) / (Fintype.card G : ℂ)
  let L := fun h : X → ℂ => ∑ x, (w x : ℂ) * f x * h x
  (∀ x, 0 < w x) → (∀ (g : G) x, w (g • x) = w x) →
  (∀ i h, fixed h → fixed (T i h)) →
  (∀ i j h, fixed h → T i (T j h) = T j (T i h)) →
  (∀ i h, fixed h → L (T i h) = χ i * L h) →
  (L (fun x => star (F x)) = ∑ x, (w x : ℂ) * (Complex.normSq (F x) : ℂ)) ∧
  ((∃ h, fixed h ∧ L h ≠ 0) ↔ F ≠ 0) ∧
  fixed (fun x => star (F x)) ∧ (F ≠ 0 → L (fun x => star (F x)) ≠ 0)) := by
  intro G X I _ _ _ _ w f T χ fixed F L hw hwi _ _ _
  have hF : fixed F := by
    intro g x
    unfold F
    congr 1
    simpa only [Equiv.coe_mulRight, mul_smul] using
      Equiv.sum_comp (Equiv.mulRight g) (fun h : G => f (h • x))
  have hstar : fixed (fun x => star (F x)) := by
    intro g x
    exact congrArg star (hF g x)
  have hlin (h : X → ℂ) (hh : fixed h) :
      L h = ∑ x, (w x : ℂ) * F x * h x := by
    have hg (g : G) : (∑ x, (w x : ℂ) * f (g • x) * h x) = L h := by
      simpa only [MulAction.toPerm_apply, hwi, hh g, L] using
        Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm X) (fun x => (w x : ℂ) * f x * h x)
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    unfold F
    simp_rw [← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have he : L (fun x => star (F x)) = ∑ x, (w x : ℂ) * (Complex.normSq (F x) : ℂ) := by
    rw [hlin _ hstar]
    simp only [mul_assoc, Complex.star_def, Complex.mul_conj]
  have hn (h : F ≠ 0) : L (fun x => star (F x)) ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    change F x ≠ 0 at hx
    have hp : 0 < ∑ y, w y * Complex.normSq (F y) :=
      Finset.sum_pos' (fun y _ => mul_nonneg (hw y).le (Complex.normSq_nonneg _))
        ⟨x, Finset.mem_univ _, mul_pos (hw x) (Complex.normSq_pos.mpr hx)⟩
    rw [he]
    exact_mod_cast hp.ne'
  refine ⟨he, ⟨?_, fun h => ⟨_, hstar, hn h⟩⟩, hstar, hn⟩
  rintro ⟨h, hh, hnz⟩ h0
  apply hnz
  rw [hlin h hh, h0]
  simp

end L424


namespace L424

lemma span {X I : Type} [Fintype X] (T : I → Module.End ℂ (X → ℂ)) (h : X → ℂ) (_hne : h ≠ 0) :
    let words := Set.range fun u : {u : List I // u.length < Fintype.card X} =>
      u.val.foldr (fun i h => T i h) h
    let S := Submodule.span ℂ words
    h ∈ S ∧ ∀ i, ∀ v ∈ S, T i v ∈ S := by
  let word := fun w : List I => w.foldr (fun i h => T i h) h
  let W := fun n : ℕ => Set.range fun u : {u : List I // u.length < n} => word u.val
  let S := fun n : ℕ => Submodule.span ℂ (W n)
  have hs : Monotone S := by
    intro a b hab
    apply Submodule.span_mono
    rintro _ ⟨⟨w,hw⟩,rfl⟩
    exact ⟨⟨w,hw.trans_le hab⟩,rfl⟩
  have hp : ∃ n ≤ Fintype.card X, S n = S (n+1) := by
    by_contra! hn
    have hr (n : ℕ) (hle : n ≤ Fintype.card X + 1) : n ≤ Module.finrank ℂ (S n) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hlt : S n < S (n+1) :=
          lt_of_le_of_ne (hs (Nat.le_succ n)) (hn n (by omega))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (Submodule.finrank_lt_finrank_of_lt hlt))
    exact Nat.not_succ_le_self _ ((hr _ le_rfl).trans ((Submodule.finrank_le _).trans_eq
      (Module.finrank_fintype_fun_eq_card ℂ)))
  obtain ⟨n,hn,he⟩ := hp
  have hh : h ∈ S n := by
    rw [he]
    exact Submodule.subset_span (s := W (n+1)) ⟨⟨[],Nat.succ_pos _⟩,rfl⟩
  have hm (i : I) : S n ≤ (S n).comap (T i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w,hw⟩, rfl⟩
    change T i (word w) ∈ S n
    rw [he]
    exact Submodule.subset_span (s := W (n+1)) ⟨⟨i::w,Nat.succ_lt_succ hw⟩,rfl⟩
  have hw (w : List I) : word w ∈ S n := by
    induction w with
    | nil => exact hh
    | cons i w ih => exact hm i ih
  have hle : S (Fintype.card X) ≤ S n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact hw _
  exact ⟨hs hn hh, fun i _ hv => hs hn (hm i (hle hv))⟩

end L424


namespace L424

lemma eig (hf : (∀ (K V I : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : I → Module.End K V) (χ : I → K) (L : V →ₗ[K] K),
  (∀ i j, Commute (T i) (T j)) → L ≠ 0 →
  (∀ i v, L (T i v) = χ i * L v) →
  let N := fun i => T i - χ i • (1 : Module.End K V)
  let d := Module.finrank K V
  ∃ P : Module.End K V, P * P = P ∧ (∀ i, Commute P (T i)) ∧ L.comp P = L ∧
    LinearMap.range P = (⨅ i, LinearMap.ker (N i ^ d)) ∧
    LinearMap.ker P = (⨆ i, LinearMap.range (N i ^ d)) ∧
    ∃ v : V, v ≠ 0 ∧ P v = v ∧ ∀ i, T i v = χ i • v))
    {X I : Type} [Fintype X] (T : I → Module.End ℂ (X → ℂ)) (χ : I → ℂ)
    (L : (X → ℂ) →ₗ[ℂ] ℂ) (S : Submodule ℂ (X → ℂ))
    (hs : ∀ i, ∀ x ∈ S, T i x ∈ S)
    (hc : ∀ i j, ∀ x ∈ S, T i (T j x) = T j (T i x))
    (hl : ∀ i, ∀ x ∈ S, L (T i x) = χ i * L x)
    (hne : ∃ x ∈ S, L x ≠ 0) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ i, T i v = χ i • v := by
  let U : I → Module.End ℂ S := fun i => (T i).restrict (hs i)
  have hu (i j : I) : Commute (U i) (U j) :=
    LinearMap.ext fun x => Subtype.ext (hc i j x.val x.property)
  have ln : L.comp S.subtype ≠ 0 := by
    obtain ⟨x,hx,h⟩ := hne
    exact fun he => h (LinearMap.congr_fun he ⟨x,hx⟩)
  obtain ⟨_,_,_,_,_,_,v,hv,_,he⟩ :=
    hf ℂ S I U χ (L.comp S.subtype) hu ln (fun i v => hl i v.val v.property)
  exact ⟨v.val, v.property, fun h => hv (Subtype.ext h),
    fun i => congrArg Subtype.val (he i)⟩

end L424


theorem Conjectures.Liuxiv.V1OrbitTraceBoundedWords : (∀ (G X I : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X]
  (w : X → ℝ) (f : X → ℂ) (T : I → Module.End ℂ (X → ℂ)) (χ : I → ℂ),
  let fixed := fun h : X → ℂ => ∀ (g : G) (x : X), h (g • x) = h x
  let F := fun x : X => (∑ g : G, f (g • x)) / (Fintype.card G : ℂ)
  let L := fun h : X → ℂ => ∑ x, (w x : ℂ) * f x * h x
  (∀ x, 0 < w x) → (∀ (g : G) x, w (g • x) = w x) →
  (∀ i h, fixed h → fixed (T i h)) →
  (∀ i j h, fixed h → T i (T j h) = T j (T i h)) →
  (∀ i h, fixed h → L (T i h) = χ i * L h) →
  (L (fun x => star (F x)) = ∑ x, (w x : ℂ) * (Complex.normSq (F x) : ℂ)) ∧
  ((∃ h, fixed h ∧ L h ≠ 0) ↔ F ≠ 0) ∧
  (F ≠ 0 →
    let words := Set.range fun u : {u : List I // u.length < Fintype.card X} =>
      u.val.foldr (fun i h => T i h) (fun x => star (F x))
    ∃ v ∈ Submodule.span ℂ words, v ≠ 0 ∧ fixed v ∧ ∀ i, T i v = χ i • v)) := by

  classical
  intro G X I _ _ _ _ w f T χ fixed F L hw hgin ht hc hl
  obtain ⟨hp,hiff,hfix,hgood⟩ := L424.av G X I w f T χ hw hgin ht hc hl
  refine ⟨hp,hiff,?_⟩
  intro hn words
  let z : X → ℂ := fun x => star (F x)
  let S := Submodule.span ℂ words
  have nz : L z ≠ 0 := hgood hn
  have hne : z ≠ 0 := by
    intro he
    apply nz
    rw [he]
    simp [L]
  obtain ⟨hz,hS⟩ := L424.span T z hne
  have hword (u : List I) : fixed (u.foldr (fun i h => T i h) z) := by
    induction u with
    | nil => exact hfix
    | cons i u ih => exact ht i _ ih
  have allfix (x : X → ℂ) (hx : x ∈ S) : fixed x := by
    induction hx using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨u,rfl⟩ := hr
      exact hword u.val
    | zero => exact fun _ _ => rfl
    | add x y _ _ h₁ h₂ => intro g u; simp only [Pi.add_apply,h₁ g u,h₂ g u]
    | smul a x _ h => intro g u; simp only [Pi.smul_apply,h g u]
  let l : (X → ℂ) →ₗ[ℂ] ℂ := {
    toFun := L
    map_add' := by intros; simp [L, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a y
      simp only [L,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring }
  obtain ⟨v,hv,hne',hv'⟩ := L424.eig Conjectures.Liuxiv.ExcursionFitting T χ l S hS
    (fun i j x hx => hc i j x (allfix x hx)) (fun i x hx => hl i x (allfix x hx))
    ⟨z,hz,nz⟩
  exact ⟨v,hv,hne',allfix v hv,hv'⟩
