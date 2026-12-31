import Mathlib

private theorem poleSum {F K : Type} [Field F] (ν : F → ℤ)
    (ha : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y))
    (u : K → F) (z : ℤ) (hu : ∀ i, u i ≠ 0 → z ≤ ν (u i)) (s : Finset K)
    (hn : ∑ i ∈ s, u i ≠ 0) : z ≤ ν (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hn ⊢
    by_cases h : u i = 0
    · rw [h, zero_add] at hn ⊢; exact ih hn
    by_cases e : ∑ j ∈ s, u j = 0
    · rw [e, add_zero]; exact hu i h
    exact (le_min (hu i h) (ih e)).trans (ha _ _ h e hn)

private theorem triangularSpan {M A : Type} (p : M → A) (t : A → M) (ht : A → ℤ)
    (pos : ∀ a, 0 ≤ ht a) (G : (M → ℂ) → Prop) (C : Set (M → ℂ))
    (val : ∀ f, G f → ∀ x, f x = f (t (p x)))
    (fin : ∀ f, G f → ∃ s : Finset A, ∀ x, f x ≠ 0 → p x ∈ s)
    (sub : ∀ f h, G f → G h → ∀ z : ℂ, G (f - z • h))
    (zero : (0 : M → ℂ) ∈ C) (add : ∀ f ∈ C, ∀ h ∈ C, f + h ∈ C)
    (sm : ∀ z : ℂ, ∀ f ∈ C, z • f ∈ C)
    (basis : ∀ a, ∃ f ∈ C, G f ∧ f (t a) ≠ 0 ∧ ∀ x, f x ≠ 0 → p x = a ∨ ht (p x) < ht a) :
    ∀ f, G f → f ∈ C := by
  classical
  have aux : ∀ N : ℕ, ∀ f, G f → (∀ x, f x ≠ 0 → ht (p x) < (N : ℤ)) → f ∈ C := by
    intro N
    induction N with
    | zero =>
      intro f hf hb
      have e : f = 0 := by
        funext x
        by_contra hn
        exact (not_lt_of_ge (pos (p x))) (by simpa using hb x hn)
      exact e.symm ▸ zero
    | succ N ih =>
      have step : ∀ s : Finset A, ∀ f, G f →
          (∀ x, f x ≠ 0 → ht (p x) < (N : ℤ) ∨ p x ∈ s ∧ ht (p x) = (N : ℤ)) → f ∈ C := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro f hf hb
          exact ih f hf fun x hx => by simpa using hb x hx
        | @insert a s ha recs =>
          intro f hf hb
          by_cases he : ht a = (N : ℤ)
          · obtain ⟨h,hC,hg,hn,hl⟩ := basis a
            let z := f (t a) / h (t a)
            have hm : f - z • h ∈ C := by
              apply recs _ (sub f h hf hg z)
              intro x hx
              change f x - z * h x ≠ 0 at hx
              have ne : p x ≠ a := by
                intro e
                apply hx
                rw [val f hf x, val h hg x, e, show z * h (t a) = f (t a) from div_mul_cancel₀ _ hn, sub_self]
              by_cases hh : h x = 0
              · rw [hh, mul_zero, sub_zero] at hx
                simpa [ne] using hb x hx
              · left
                rw [← he]
                exact (hl x hh).resolve_left ne
            simpa using add _ hm _ (sm z h hC)
          · apply recs f hf
            intro x hx
            rcases hb x hx with h|⟨hm,heq⟩
            · exact Or.inl h
            exact Or.inr ⟨(Finset.mem_insert.mp hm).resolve_left (fun e => he (e ▸ heq)), heq⟩
      intro f hf hb
      obtain ⟨s,hs⟩ := fin f hf
      apply step s f hf
      intro x hx
      have h := hb x hx
      exact or_iff_not_imp_left.mpr fun hn => ⟨hs x hx, by omega⟩
  intro f hf
  obtain ⟨s,hs⟩ := fin f hf
  apply aux (s.sup (fun a => (ht a).toNat) + 1) f hf
  intro x hx
  have h := Finset.le_sup (f := fun a => (ht a).toNat) (hs x hx)
  omega

theorem Conjectures.LanglandsBridges.BridgeV1CartanHeckeGeneration : (by
  classical
  exact
    ∀ (M A F I J : Type) [Group M] [AddCommMonoid A] [Field F] [Fintype I]
      (D : Subgroup M) (b : Multiplicative A →* M) (p : M → A)
      (ν : F → ℤ) (n : I → ℕ) (ρ : ∀ i, M →* Matrix (Fin (n i)) (Fin (n i)) F)
      (w : I → A →+ ℤ) (g : J → A) (H : J → M → ℂ),
    let t := fun a => b (Multiplicative.ofAdd a)
    let ht := fun a => ∑ i, w i a
    let r := fun a : M ⧸ D => Quotient.out a
    let good := fun h : M → ℂ =>
      (∀ x, ∀ k ∈ D, h (k*x) = h x ∧ h (x*k) = h x) ∧
      (Function.support (fun a => h (r a))).Finite
    let conv := fun (f h : M → ℂ) (x : M) => ∑ᶠ a, f (r a) * h ((r a)⁻¹*x)
    let one := Set.indicator (D : Set M) (fun _ => (1 : ℂ))
    let leading := fun (f : M → ℂ) (a : A) =>
      good f ∧ f (t a) ≠ 0 ∧ ∀ x, f x ≠ 0 → p x = a ∨ ht (p x) < ht a
    (∀ x a, p x = a ↔ ∃ k ∈ D, ∃ l ∈ D, x = k * t a * l) →
    (∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y) →
    (∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y)) →
    (∀ i x, (∀ a c, ρ i x a c ≠ 0 → -w i (p x) ≤ ν (ρ i x a c)) ∧
      ∃ a c, ρ i x a c ≠ 0 ∧ ν (ρ i x a c) = -w i (p x)) →
    (∀ a, 0 ≤ ht a) → (∀ a c, (∀ i, w i a = w i c) → a = c) →
    (∀ f h, good f → good h → good (conv f h)) →
    AddSubmonoid.closure (Set.range g) = ⊤ →
    (∀ j, leading (H j) (g j)) →
    (∀ x y i, w i (p (x*y)) ≤ w i (p x) + w i (p y)) ∧
    (∀ f h a c, leading f a → leading h c →
      leading (conv f h) (a+c) ∧ ∃ m : ℕ, 0 < m ∧
        conv f h (t (a+c)) = m * f (t a) * h (t c)) ∧
    ∀ C : Set (M → ℂ), Set.range H ⊆ C → one ∈ C →
      (∀ f ∈ C, ∀ h ∈ C, f + h ∈ C) →
      (∀ a : ℂ, ∀ f ∈ C, a • f ∈ C) →
      (∀ f ∈ C, ∀ h ∈ C, conv f h ∈ C) →
      ∀ h, good h → h ∈ C) := by
  classical
  intro M A F I J _ _ _ _ D b p ν n ρ w g H t ht r good conv one leading
    cart vm va mat pos sep closed gen lead
  have sub : ∀ x y i, w i (p (x*y)) ≤ w i (p x) + w i (p y) := by
    intro x y i
    obtain ⟨a,c,hn,he⟩ := (mat i (x*y)).2
    rw [map_mul, Matrix.mul_apply] at hn he
    have h := poleSum ν va (fun j => ρ i x a j * ρ i y j c)
      (-(w i (p x) + w i (p y))) (by
        intro j hj
        obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hj
        rw [vm _ _ hx hy]
        have h1 := (mat i x).1 _ _ hx
        have h2 := (mat i y).1 _ _ hy
        omega) Finset.univ hn
    rw [he] at h
    exact neg_le_neg_iff.mp h
  have ta : ∀ a c, t (a+c) = t a * t c := fun a c => map_mul b (Multiplicative.ofAdd a) (Multiplicative.ofAdd c)
  have tz : t 0 = 1 := map_one b
  have pt : ∀ a, p (t a) = a := fun a => (cart _ _).mpr ⟨1,D.one_mem,1,D.one_mem,by simp⟩
  have val : ∀ f, good f → ∀ x a, p x = a → f x = f (t a) := by
    intro f hf x a e
    obtain ⟨k,hk,l,hl,rfl⟩ := (cart x a).mp e
    rw [(hf.1 _ l hl).2, (hf.1 _ k hk).1]
  have rep : ∀ x : M, ∃ k ∈ D, r (x : M ⧸ D) = x*k := by
    intro x
    have e : (x : M ⧸ D) = (r (x : M ⧸ D) : M ⧸ D) := (Quotient.out_eq _).symm
    exact ⟨_, QuotientGroup.eq.mp e, (mul_inv_cancel_left _ _).symm⟩
  have hadd : ∀ a c, ht (a+c) = ht a + ht c := by
    intro a c
    simp [ht, Finset.sum_add_distrib]
  have top : ∀ x y, p (x*y) = p x + p y ∨ ht (p (x*y)) < ht (p x) + ht (p y) := by
    intro x y
    rw [← hadd]
    have le : ∀ i, w i (p (x*y)) ≤ w i (p x + p y) := fun i => by rw [map_add]; exact sub x y i
    by_cases e : ∀ i, w i (p (x*y)) = w i (p x + p y)
    · exact Or.inl (sep _ _ e)
    obtain ⟨i,hi⟩ := not_forall.mp e
    exact Or.inr (Finset.sum_lt_sum (fun j _ => le j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (le i) hi⟩)
  have prod : ∀ f h a c, leading f a → leading h c →
      leading (conv f h) (a+c) ∧ ∃ m : ℕ, 0 < m ∧ conv f h (t (a+c)) = m * f (t a) * h (t c) := by
    intro f h a c hf hh
    let u := fun (x : M) (q : M ⧸ D) => f (r q) * h ((r q)⁻¹*x)
    have fin : ∀ x, (Function.support (u x)).Finite := by
      intro x
      exact hf.1.2.subset fun q hq => (mul_ne_zero_iff.mp (show u x q ≠ 0 from hq)).1
    have bound : ∀ x q, u x q ≠ 0 → ht (a+c) ≤ ht (p x) →
        p x = a+c ∧ p (r q) = a ∧ p ((r q)⁻¹*x) = c := by
      intro x q hn he
      obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
      have l := hf.2.2 _ h1
      have k := hh.2.2 _ h2
      have d := top (r q) ((r q)⁻¹*x)
      rw [mul_inv_cancel_left] at d
      rw [hadd] at he
      have bnd : ht (p x) ≤ ht (p (r q)) + ht (p ((r q)⁻¹*x)) := by
        rcases d with e|e
        · rw [e,hadd]
        · exact e.le
      have l' := l.imp_left (congrArg ht)
      have k' := k.imp_left (congrArg ht)
      have ea := l.resolve_right (by omega)
      have ec := k.resolve_right (by omega)
      rw [ea,ec] at d
      exact ⟨d.resolve_right (not_lt.mpr he),ea,ec⟩
    let X := t (a+c)
    let s := (fin X).toFinset
    have hpos : 0 < s.card := by
      apply Finset.card_pos.mpr
      refine ⟨(t a : M ⧸ D), (fin X).mem_toFinset.mpr ?_⟩
      change f (r (t a : M ⧸ D)) * h ((r (t a : M ⧸ D))⁻¹ * t (a+c)) ≠ 0
      obtain ⟨k,hk,e⟩ := rep (t a)
      rw [e,ta,mul_inv_rev,mul_assoc,inv_mul_cancel_left,(hf.1.1 _ k hk).2,(hh.1.1 _ _ (D.inv_mem hk)).1]
      exact mul_ne_zero hf.2.1 hh.2.1
    have eq : conv f h X = (s.card : ℂ) * f (t a) * h (t c) := by
      change ∑ᶠ q, u X q = _
      rw [finsum_eq_sum_of_support_subset _ (s := s) (by intro q hq; exact (fin X).mem_toFinset.mpr hq)]
      calc
        _ = ∑ _q ∈ s, f (t a) * h (t c) := by
          apply Finset.sum_congr rfl
          intro q hq
          have d := bound X q ((fin X).mem_toFinset.mp hq) (by rw [show p X = a+c from pt _])
          unfold u
          rw [val f hf.1 _ _ d.2.1,val h hh.1 _ _ d.2.2]
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    refine ⟨⟨closed _ _ hf.1 hh.1, ?_, ?_⟩,s.card,hpos,eq⟩
    · change conv f h X ≠ 0
      rw [eq]
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hpos.ne') hf.2.1) hh.2.1
    · intro x hx
      apply or_iff_not_imp_right.mpr
      intro he
      by_contra ne
      apply hx
      change ∑ᶠ q, u x q = 0
      have hz : u x = 0 := funext fun q => by
        by_contra hn
        exact ne (bound x q hn (le_of_not_gt he)).1
      rw [hz]; simp
  refine ⟨sub,prod,?_⟩
  intro C inc unit add sm mul
  have lone : leading one 0 := by
    have mem : ∀ x, one x ≠ 0 → x ∈ D := by
      intro x hx
      by_contra hn
      exact hx (Set.indicator_of_notMem hn _)
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro x k hk
      have l : k*x ∈ D ↔ x ∈ D := ⟨fun h => by simpa using D.mul_mem (D.inv_mem hk) h,D.mul_mem hk⟩
      have r' : x*k ∈ D ↔ x ∈ D := ⟨fun h => by simpa using D.mul_mem h (D.inv_mem hk),fun h => D.mul_mem h hk⟩
      simp [one,Set.indicator,l,r']
    · apply (Set.finite_singleton ((1 : M) : M ⧸ D)).subset
      intro q hq
      have e : (r q : M ⧸ D) = ((1 : M) : M ⧸ D) := QuotientGroup.eq.mpr (by simpa using D.inv_mem (mem _ hq))
      exact (Quotient.out_eq q).symm.trans e
    · simp [one,tz]
    · intro x hx
      exact Or.inl ((cart x 0).mpr ⟨x,mem _ hx,1,D.one_mem,by simp [tz]⟩)
  have basis : ∀ a, ∃ f ∈ C, leading f a := by
    intro a
    have ha : a ∈ AddSubmonoid.closure (Set.range g) := by rw [gen]; trivial
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      exact ⟨H j,inc ⟨j,rfl⟩,lead j⟩
    | zero => exact ⟨one,unit,lone⟩
    | add a c _ _ ia ic =>
      obtain ⟨f,hf,lf⟩ := ia
      obtain ⟨h,hh,lh⟩ := ic
      exact ⟨_,mul f hf h hh,(prod f h a c lf lh).1⟩
  refine triangularSpan p t ht pos good C (fun f hf x => val f hf x _ rfl) ?_ ?_
    (by simpa using sm 0 one unit) add sm basis
  · intro f hf
    refine ⟨(hf.2.image (fun q => p (r q))).toFinset,?_⟩
    intro x hx
    rw [Set.Finite.mem_toFinset]
    refine ⟨(x : M ⧸ D),?_,?_⟩
    · obtain ⟨k,hk,e⟩ := rep x
      change f (r (x : M ⧸ D)) ≠ 0
      rwa [e,(hf.1 _ k hk).2]
    · obtain ⟨k,hk,e⟩ := rep x
      obtain ⟨l,hl,m,hm,ex⟩ := (cart x (p x)).mp rfl
      exact (cart _ _).mpr ⟨l,hl,m*k,D.mul_mem hm hk,by rw [e,← mul_assoc,← ex]⟩
  · intro f h hf hh z
    constructor
    · intro x k hk
      simp only [Pi.sub_apply,Pi.smul_apply,(hf.1 x k hk).1,(hf.1 x k hk).2,(hh.1 x k hk).1,(hh.1 x k hk).2,and_self]
    · apply (hf.2.union hh.2).subset
      intro q hq
      change f (r q) - z * h (r q) ≠ 0 at hq
      change f (r q) ≠ 0 ∨ h (r q) ≠ 0
      by_contra! e
      simp [e.1,e.2] at hq
