import Mathlib

private theorem orbitTrace {k : Type} [Field k] {d u : ℕ}
    (p : (Matrix (Fin d) (Fin d) k)ˣ) (s : (Matrix (Fin u) (Fin u) k)ˣ)
    (f t : Matrix (Fin u) (Fin d) k) (b : Matrix (Fin d) (Fin u) k)
    (h : t * p.val = s.val * f) :
    Matrix.trace ((s⁻¹).val * t * b) = Matrix.trace ((p⁻¹).val * b * f) := by
  have he : (s⁻¹).val * t = f * (p⁻¹).val := by
    calc
      _ = (s⁻¹).val * (t * p.val) * (p⁻¹).val := by simp [Matrix.mul_assoc]
      _ = _ := by rw [h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [he, Matrix.mul_assoc, Matrix.trace_mul_comm]

private theorem orbitSpan {k I E : Type} [Field k] [AddCommGroup E] [Module k E]
    (v : I → E) (hv : Submodule.span k (Set.range v) = ⊤)
    (f g : E →ₗ[k] k) (h : ∀ i, f (v i) = g (v i)) (x : E) : f x = g x := by
  have hh : Submodule.span k (Set.range v) ≤ LinearMap.ker (f - g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact sub_eq_zero.mpr (h i)
  rw [hv] at hh
  exact sub_eq_zero.mp (show f x - g x = 0 from hh (show x ∈ (⊤ : Submodule k E) from trivial))

private theorem orbitSingle {k I : Type} [Field k] (f g : (I →₀ k) →ₗ[k] k)
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) (x : I →₀ k) : f x = g x := by
  have e : f = g := by ext i; exact h i
  rw [e]

private theorem orbitMap {k J E F : Type} [Field k] [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F] (O : Subring k) (T : J → Module.End k E)
    (U : J → Module.End k F) (f : E →ₗ[k] F) (h : ∀ j v, f (T j v) = U j (f v))
    (x : E) (hx : ∃ M : Submodule O E, M.FG ∧ x ∈ M ∧ ∀ j v, v ∈ M → T j v ∈ M) :
    ∃ M : Submodule O F, M.FG ∧ f x ∈ M ∧ ∀ j v, v ∈ M → U j v ∈ M := by
  obtain ⟨M, hm, hx, ht⟩ := hx
  refine ⟨M.map (f.restrictScalars O), hm.map _, ⟨x, hx, rfl⟩, ?_⟩
  rintro j _ ⟨v, hv, rfl⟩
  exact ⟨T j v, ht j v hv, h j v⟩

theorem Conjectures.LanglandsBridges.V3PairOrbitToHeckeFiniteExcursion : (by
  classical
  exact
    ∀ (k G W Z X Y N V H D J : Type) [Field k] [CharZero k] [Group G] [Group W]
      [AddCommGroup V] [Module k V] [AddCommGroup H] [Module k H]
      [AddCommGroup D] [Module k D]
      (O : Subring k) (S T : Set G) (q : G →* W) (R : G →* Module.End k H)
      (ρ : Z → W →* Module.End k V) (δ : W →* Module.End k V)
      (A : Submodule k (Z → Module.Dual k V)) (B : Submodule k (Z → k))
      (x : V) (ξ : Module.Dual k V) (a₀ : B)
      (π : (Y →₀ k) →ₗ[k] H) (rel : N → Y →₀ k) (w : Y → Module.Dual k A)
      (P : B →ₗ[k] Module.Dual k (X →₀ k))
      (C : Submodule k (X →₀ k)) (cr : (X →₀ k) →ₗ[k] D)
      (an : D →ₗ[k] (X →₀ k)) (sp : D →ₗ[k] H)
      (TC : J → Module.End k (X →₀ k)) (TD : J → Module.End k D) (TH : J → Module.End k H)
      (y₀ : Y → D) (lift : Y → Y →₀ k) (unit : X → Y →₀ k),
    let hf := fun (E : Type) [AddCommGroup E] [Module k E] (T : J → Module.End k E) (u : E) =>
      ∃ M : Submodule O E, M.FG ∧ u ∈ M ∧ ∀ j v, v ∈ M → T j v ∈ M
    let raw := fun (a : A) (h : Y →₀ k) => h.sum fun i c => c * w i a
    let pt := fun i : Y => π (Finsupp.single i 1)
    let L := P a₀
    Function.Surjective q → Subgroup.closure (S ∪ T) = ⊤ →
    (∀ u : W, ∀ a : A, ∃ b : A, ∀ z, b.val z = (a.val z).comp (ρ z u)) →
    Function.Surjective π → LinearMap.ker π = Submodule.span k (Set.range rel) →
    (∀ n a, raw a (rel n) = 0) →
    (∀ g ∈ T, ∀ a : A, ∃ a' : A, (∀ z, a'.val z = (a.val z).comp (ρ z (q g))) ∧
      ∀ i, ∃ h, π h = R g (pt i) ∧ raw a h = w i a') →
    (∀ g ∈ S, ∃ (I I' : Type) (e : I ≃ I') (l : I → Y) (r : I' → Y)
      (m : I → ℕ) (m' : I' → ℕ) (d u : I → Bool → ℕ)
      (P₁ : ∀ i j, (Matrix (Fin (d i j)) (Fin (d i j)) k)ˣ)
      (P₂ : ∀ i j, (Matrix (Fin (u i j)) (Fin (u i j)) k)ˣ)
      (f f' : ∀ i j, Matrix (Fin (u i j)) (Fin (d i j)) k)
      (b b' : ∀ i j, A →ₗ[k] Matrix (Fin (d i j)) (Fin (u i j)) k),
      let str := fun v : Bool → k => v false - v true
      Submodule.span k (Set.range (pt ∘ l)) = ⊤ ∧
      (∀ i, R g (pt (l i)) = pt (r (e i))) ∧
      (∀ i, 0 < m i ∧ m i = m' (e i)) ∧
      (∀ i a, w (l i) a = (str fun j => Matrix.trace
        (((P₁ i j)⁻¹).val * b i j a * f i j)) / (m i : k)) ∧
      (∀ i a, w (r (e i)) a = (str fun j => Matrix.trace
        (((P₂ i j)⁻¹).val * f' i j * b' i j a)) / (m' (e i) : k)) ∧
      (∀ i j, f' i j * (P₁ i j).val = (P₂ i j).val * f i j) ∧
      (∀ a : A, ∃ a' : A, (∀ z, a'.val z = (a.val z).comp (ρ z (q g))) ∧ ∀ i j, b' i j a = b i j a')) →
    (∀ a : A, ∃ b : B, (∀ z, b.val z = a.val z x) ∧
      ∀ i, π (unit i) = sp (cr (Finsupp.single i 1)) ∧
        raw a (unit i) = P b (Finsupp.single i 1)) →
    Submodule.span k (Set.range y₀) = ⊤ →
    (∀ b : B, ∃ a : A, (∀ z, a.val z = b.val z • ξ) ∧
      ∀ y, π (lift y) = sp (y₀ y) ∧ raw a (lift y) = P b (an (y₀ y))) →
    (∀ z, a₀.val z ≠ 0 → ∃ u : V ≃ₗ[k] V, u x = x ∧ (∀ v, ξ (u v) = ξ v) ∧
      ∀ g v, ρ z g (u v) = u (δ g v)) →
    (∀ h : C, hf _ TC h.val) →
    (∀ j h, cr (TC j h) = TD j (cr h)) →
    (∀ j d, sp (TD j d) = TH j (sp d)) →
    (∀ j g h, R g (TH j h) = TH j (R g h)) →
    (∀ h, hf _ TH h → ∃! d : D, hf _ TD d ∧ sp d = h) →
    (∀ g (h : C) d, hf _ TD d → sp d = R g (sp (cr h.val)) → an d ∈ C) →
    (∃! Q : A →ₗ[k] Module.Dual k H, (∀ a h, Q a (π h) = raw a h) ∧
      (∀ u : W, ∀ a : A, ∃ b : A, (∀ z, b.val z = (a.val z).comp (ρ z u)) ∧
        ∀ g, q g = u → ∀ h, Q a (R g h) = Q b h) ∧
      (∀ a : A, ∃ b : B, (∀ z, b.val z = a.val z x) ∧ ∀ h, Q a (sp (cr h)) = P b h) ∧
      (∀ b : B, ∃ a : A, (∀ z, a.val z = b.val z • ξ) ∧ ∀ d, P b (an d) = Q a (sp d))) ∧
    ∃! U : G → C →ₗ[k] D,
      (∀ g h, hf _ TD (U g h) ∧ sp (U g h) = R g (sp (cr h.val))) ∧
      (∀ g h, an (U g h) ∈ C) ∧
      ∃! E : G → Module.End k C,
        (∀ g h, (E g h).val = an (U g h)) ∧
        (∀ g h, L (E g h).val = ξ (δ (q g) x) * L h.val) ∧
        (∀ g h d, sp d = R g (sp (cr h.val)) → L (an d) = L (E g h).val) ∧
        (∀ g g', q g = q g' → ∀ b h, P b (E g h).val = P b (E g' h).val) ∧
        ((∀ h : C, (∀ b, P b h.val = 0) → h = 0) →
          ∃! E₀ : W → Module.End k C, ∀ g, E₀ (q g) = E g)) := by
  classical
  intro k G W Z X Y N V H D J _ _ _ _ _ _ _ _ _ _ O S T q R ρ δ A B x ξ a₀ π rel w P C cr an sp TC TD TH y₀ lift unit
  intro hf raw pt L hq hgen ha hπ hk hr ht hs hu hy hl hi hc hcr hsp hR hd hC
  let F := Finsupp.linearCombination k w
  have fr (a : A) (v : Y →₀ k) : F v a = raw a v := by
    change (v.sum fun i c => c • w i) a = _
    simp [Finsupp.sum, raw, LinearMap.sum_apply]
  obtain ⟨s, hsπ⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.mpr hπ)
  have secπ (h : H) : π (s h) = h := DFunLike.congr_fun hsπ h
  let Q : A →ₗ[k] Module.Dual k H := (F.comp s).flip
  have desc (a : A) (v : Y →₀ k) : Q a (π v) = raw a v := by
    have le : LinearMap.ker π ≤ LinearMap.ker F := by
      rw [hk]
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro b
      exact (fr b _).trans (hr n b)
    have he := LinearMap.mem_ker.mp (le (LinearMap.mem_ker.mpr
      (show π (s (π v) - v) = 0 by rw [map_sub, secπ, sub_self])))
    rw [map_sub, sub_eq_zero] at he
    change F (s (π v)) a = _
    rw [he, fr]
  have qp (a : A) (i : Y) : Q a (pt i) = w i a := by
    unfold pt
    rw [desc]
    simp [raw]
  choose act pact using ha
  have uniq (u : W) (a b : A) (hb : ∀ z, b.val z = (a.val z).comp (ρ z u)) : b = act u a :=
    Subtype.ext (funext fun z => (hb z).trans (pact u a z).symm)
  have one (a : A) : act 1 a = a := by
    apply Subtype.ext
    funext z
    rw [pact, map_one]
    apply LinearMap.ext
    intro v
    rfl
  have mul (u v : W) (a : A) : act (u*v) a = act v (act u a) := by
    apply Subtype.ext
    funext z
    rw [pact, pact, pact, map_mul]
    rfl
  have tr (g : G) : ∀ a h, Q a (R g h) = Q (act (q g) a) h := by
    have mem : g ∈ Subgroup.closure (S ∪ T) := by rw [hgen]; trivial
    induction mem using Subgroup.closure_induction with
    | mem g hg =>
      intro a h
      rcases hg with hg | hg
      · obtain ⟨I,I',e,l,r,m,m',d,u,p,s₂,f,t,b,b',hspan,hmove,hm,hw,hw',hft,hb⟩ := hs g hg
        obtain ⟨a',ea',eb⟩ := hb a
        rw [← uniq _ _ _ ea']
        refine orbitSpan (pt ∘ l) hspan ((Q a).comp (R g)) (Q a') ?_ h
        intro i
        change Q a (R g (pt (l i))) = Q a' (pt (l i))
        rw [hmove, qp, qp, hw', hw, (hm i).2]
        have eqt (j : Bool) : Matrix.trace (((s₂ i j)⁻¹).val * t i j * b' i j a) =
            Matrix.trace (((p i j)⁻¹).val * b i j a' * f i j) := by
          rw [eb]; exact orbitTrace _ _ _ _ _ (hft i j)
        simp only [eqt]
      · obtain ⟨a',ea',hw⟩ := ht g hg a
        rw [← uniq _ _ _ ea']
        obtain ⟨v, rfl⟩ := hπ h
        refine orbitSingle (((Q a).comp (R g)).comp π) ((Q a').comp π) ?_ v
        intro i
        obtain ⟨y, ey, wy⟩ := hw i
        change Q a (R g (pt i)) = Q a' (pt i)
        rw [← ey, desc, wy, qp]
    | one => intro a h; simp only [map_one, one, Module.End.one_apply]
    | mul g g' _ _ ih ih' =>
      intro a h
      rw [map_mul, map_mul, mul, Module.End.mul_apply, ih, ih']
    | inv g _ ih =>
      intro a h
      have eq := ih (act (q g⁻¹) a) (R g⁻¹ h)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, ← mul,
        ← map_mul, inv_mul_cancel, map_one, one] at eq
      exact eq.symm
  have create (a : A) : ∃ b : B, (∀ z, b.val z = a.val z x) ∧ ∀ v, Q a (sp (cr v)) = P b v := by
    obtain ⟨b, hb, hw⟩ := hu a
    refine ⟨b, hb, orbitSingle ((Q a).comp (sp.comp cr)) (P b) ?_⟩
    intro i
    simp only [LinearMap.comp_apply, ← (hw i).1, desc, (hw i).2]
  have annih (b : B) : ∃ a : A, (∀ z, a.val z = b.val z • ξ) ∧ ∀ d, P b (an d) = Q a (sp d) := by
    obtain ⟨a, ha', hw⟩ := hl b
    refine ⟨a, ha', orbitSpan y₀ hy ((P b).comp an) ((Q a).comp sp) ?_⟩
    intro i
    simp only [LinearMap.comp_apply, ← (hw i).1, desc, (hw i).2]
  constructor
  · refine ⟨Q, ⟨desc, ?_, create, annih⟩, ?_⟩
    · exact fun u a => ⟨act u a, pact u a, fun g eg => by rw [← eg]; exact tr g a⟩
    · intro Q' hQ
      apply LinearMap.ext
      intro a
      apply LinearMap.ext
      intro h
      obtain ⟨v, rfl⟩ := hπ h
      exact (hQ.1 a v).trans (desc a v).symm
  have fin (g : G) (h : C) := hd _ (orbitMap O TH TH (R g) (fun j => hR j g) _
    (orbitMap O TD TH sp hsp _ (orbitMap O TC TD cr hcr _ (hc h))))
  choose u eu using fun g h => (fin g h).exists
  have add (d e : D) (hd' : hf _ TD d) (he : hf _ TD e) : hf _ TD (d+e) := by
    obtain ⟨M, fm, dm, tm⟩ := hd'
    obtain ⟨N', fn, en, tn⟩ := he
    refine ⟨M ⊔ N', fm.sup fn, Submodule.mem_sup.mpr ⟨d,dm,e,en,rfl⟩, ?_⟩
    intro j v hv
    obtain ⟨a, ha', b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, tm j a ha', _, tn j b hb, rfl⟩
  let U : G → C →ₗ[k] D := fun g =>
    { toFun := u g
      map_add' := by
        intro a b
        exact (fin g (a+b)).unique (eu g _) ⟨add _ _ (eu g a).1 (eu g b).1, by
          simp only [map_add, (eu g a).2, (eu g b).2, Submodule.coe_add]⟩
      map_smul' := by
        intro c a
        change u g (c • a) = c • u g a
        refine (fin g (c • a)).unique (eu g _) ⟨?_, by simp only [map_smul, (eu g a).2, Submodule.coe_smul_of_tower]⟩
        exact orbitMap O TD TD (c • LinearMap.id) (fun j v => (map_smul (TD j) c v).symm) _ (eu g a).1 }
  have cu (g : G) (h : C) : an (U g h) ∈ C := hC g h _ (eu g h).1 (eu g h).2
  refine ⟨U, ⟨eu, cu, ?_⟩, ?_⟩
  · let E : G → Module.End k C := fun g => (an.comp (U g)).codRestrict C (cu g)
    have ev (b : B) (g : G) (h : C) (a : A) (ea : ∀ d, P b (an d) = Q a (sp d)) :
        P b (E g h).val = Q (act (q g) a) (sp (cr h.val)) := by
      change P b (an (u g h)) = _
      rw [ea, (eu g h).2, tr]
    have same (g g' : G) (eg : q g = q g') (b : B) (h : C) : P b (E g h).val = P b (E g' h).val := by
      obtain ⟨a, _, ea⟩ := annih b
      rw [ev b g h a ea, ev b g' h a ea, eg]
    refine ⟨E, ⟨fun _ _ => rfl, ?_, ?_, same, ?_⟩, ?_⟩
    · intro g h
      obtain ⟨a, ha', ea⟩ := annih a₀
      obtain ⟨b, hb, eb⟩ := create (act (q g) a)
      have be : b = ξ (δ (q g) x) • a₀ := by
        apply Subtype.ext
        funext z
        rw [hb, pact, LinearMap.comp_apply, ha']
        change a₀.val z * ξ (ρ z (q g) x) = ξ (δ (q g) x) * a₀.val z
        by_cases hz : a₀.val z = 0
        · simp [hz]
        obtain ⟨v, vx, vξ, vr⟩ := hi z hz
        have ve := vr (q g) x
        rw [vx] at ve
        rw [ve, vξ, mul_comm]
      unfold L
      rw [ev a₀ g h a ea, eb, be, map_smul]
      rfl
    · intro g h d ed
      obtain ⟨a, _, ea⟩ := annih a₀
      change P a₀ (an d) = P a₀ (an (u g h))
      rw [ea, ea, ed, (eu g h).2]
    · intro sep
      choose t et using hq
      have eq (g g' : G) (e : q g = q g') : E g = E g' := by
        apply LinearMap.ext
        intro h
        apply sub_eq_zero.mp
        apply sep
        intro b
        rw [Submodule.coe_sub, map_sub, same g g' e, sub_self]
      refine ⟨fun v => E (t v), fun g => eq _ _ (et _), ?_⟩
      intro E' he
      funext v
      exact (congrArg E' (et v)).symm.trans (he (t v))
    · intro E' he
      funext g
      apply LinearMap.ext
      intro h
      exact Subtype.ext (he.1 g h)
  · intro U' he
    funext g
    apply LinearMap.ext
    intro h
    exact (fin g h).unique (he.1 g h) (eu g h)
