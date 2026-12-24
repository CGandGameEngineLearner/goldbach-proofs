import Mathlib

theorem Conjectures.CenterManuscripts.PlaneModelFromPointed : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; (∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, one l → ∃ w ∈ f l, one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = (poly l).totalDegree ∧ ((Z l).Infinite ↔ (Z w).Infinite)) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec f ∧ ∀ l, one l → ∃ v ∈ f l, v.Nodup ∧ v.length ≤ 16 ∧ (∀ u ∈ v, u ∈ Z l ∧ ¬ bad l u) ∧ ((Z l).Finite → ∀ u ∈ Z l, ¬ bad l u → u ∈ v)) → (∃ f : List (ℤ × ℕ × ℕ) × (ℚ × ℚ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l u, one l → u ∈ Z l → ¬ bad l u → ∃ w ∈ f (l,u), one w ∧ (∀ v, ¬ bad w v) ∧ (3 ≤ (poly w).totalDegree ∧ (poly w).totalDegree ≤ 16) ∧ ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z l).Infinite ↔ (Z w).Infinite)) → (∃ F : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec F ∧ ∀ l, one l → ∃ q ∈ F l, one q ∧ (∀ u, ¬ bad q u) ∧ ((poly q).totalDegree = (poly l).totalDegree ∨ (3 ≤ (poly q).totalDegree ∧ (poly q).totalDegree ≤ 16)) ∧ ((Z l).Infinite ↔ (Z q).Nonempty) ∧ ((Z l).Infinite ↔ (Z q).Infinite))) := by
  classical
  intro poly Z absq high K par one bad
  rintro ⟨f,hf,hclean⟩ ⟨g,hg,hlist⟩ ⟨h,hh,hpoint⟩
  let emp : List (ℚ × ℚ) → Bool := fun v : List (ℚ × ℚ) => List.casesOn v true fun _ _ => false
  let top : List (ℚ × ℚ) → (ℚ × ℚ) := fun v : List (ℚ × ℚ) => List.casesOn v ((0,0) : ℚ × ℚ) fun x _ => x
  have he : Primrec emp :=
    Primrec.list_casesOn (h := fun _ _ => false) Primrec.id (Primrec.const _) (Primrec.const _)
  have ht : Primrec top :=
    Primrec.list_casesOn (h := fun _ z => z.1) Primrec.id (Primrec.const _)
      (Primrec.fst.comp Primrec.snd)
  let act := fun w v => bif emp v then Part.some w else h (w,top v)
  have ha : Partrec₂ act := Partrec.cond (he.to_comp.comp Computable.snd)
    Computable.fst (hh.comp (Computable.fst.pair (ht.to_comp.comp Computable.snd)))
  refine ⟨fun l => (f l).bind fun w => (g w).bind (act w),
    hf.bind ((hg.bind ha).comp Computable.snd),?_⟩
  intro l hl
  obtain ⟨w,hw,hw₁,hw₂,hd,hi⟩ := hclean l hl
  obtain ⟨v,hv,_,_,hmem,hex⟩ := hlist w hw₁
  cases v with
  | nil =>
    refine ⟨w,Part.mem_bind_iff.mpr ⟨w,hw,Part.mem_bind_iff.mpr ⟨[],hv,Part.mem_some _⟩⟩,
      hw₁,hw₂,.inl hd,hi.trans ⟨Set.Infinite.nonempty,?_⟩,hi⟩
    rintro ⟨u,hu⟩ hfin
    exact List.not_mem_nil (hex hfin u hu (hw₂ u))
  | cons u us =>
    obtain ⟨hu,hs⟩ := hmem u (by simp)
    obtain ⟨q,hq,hq₁,hq₂,hq₃,hq₄,hq₅⟩ := hpoint w u hw₁ hu hs
    exact ⟨q,Part.mem_bind_iff.mpr ⟨w,hw,Part.mem_bind_iff.mpr ⟨u::us,hv,hq⟩⟩,
      hq₁,hq₂,.inr hq₃,hi.trans hq₄,hi.trans hq₅⟩
