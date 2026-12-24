import Mathlib

/-!
# Task L-center-manuscripts-model-search-from-verification

Source of the statement: the center manuscript on plane curves of genus one, the part on models.
The proof uses Mathlib only. I wrote it for this file.

Steps of the proof.
1. The function codes a target and two triples as one natural number. A search with `Nat.rfind`
   finds the first code that the given verifier accepts. The function gives the target.
2. The source is legal, thus the verifier has a value for each code. A certificate exists by
   the hypothesis, thus the search stops.
3. The certificate that the search finds satisfies the five conditions of the verifier. The
   given transport statement changes the last two conditions into the two conclusions.
-/

theorem Conjectures.CenterManuscripts.ModelSearchFromVerification : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let M := List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let ev := fun (l : List (ℤ × ℕ × ℕ)) (u : K × K) => MvPolynomial.aeval ![u.1,u.2] (poly l); let U := fun l (p : M) => {u : K × K | ev l u = 0 ∧ ev p.1 u ≠ 0}; let act := fun (p : M) (u : K × K) => (ev p.2.1 u / ev p.1 u, ev p.2.2 u / ev p.1 u); let iso := fun l w p q => (U l p).Nonempty ∧ (U w q).Nonempty ∧ (∀ u ∈ U l p, act p u ∈ U w q ∧ act q (act p u) = u) ∧ (∀ u ∈ U w q, act q u ∈ U l p ∧ act p (act q u) = u); let X := fun l (p : M) => Z l ∩ Z p.1; let balanced := fun l w p q (B : List (ℚ × ℚ)) => (∀ u ∈ B, u ∈ X l p) ∧ {u | u ∈ X l p ∧ u ∉ B}.ncard = (X w q).ncard; let ok := fun l (B : List (ℚ × ℚ)) (n : ℕ) (e : Bool) w p q => one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ iso l w p q ∧ (e = true → balanced l w p q B); (∃ f : List (ℤ × ℕ × ℕ) × List (ℚ × ℚ) × ℕ × Bool × List (ℤ × ℕ × ℕ) × M × M →. Bool, Partrec f ∧ ∀ l B n e w p q, one l → ∃ b ∈ f (l,B,n,e,w,p,q), (b = true ↔ ok l B n e w p q)) → (∀ l w p q, absq l → absq w → iso l w p q → (((Z l).Infinite ↔ (Z w).Infinite) ∧ ∀ B, balanced l w p q B → Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B}))) → (∃ f : List (ℤ × ℕ × ℕ) × List (ℚ × ℚ) × ℕ × Bool →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l B n e, one l → (∃ w p q, ok l B n e w p q) → ∃ w ∈ f (l,B,n,e), one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = n ∧ ((Z l).Infinite ↔ (Z w).Infinite) ∧ (e = true → Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B})))) := by
  classical
  intro poly Z absq high K par one bad M ev U act iso X balanced ok h1 h2
  obtain ⟨f1, hf1, h1s⟩ := h1
  have hp : Partrec₂ (fun (y : List (ℤ × ℕ × ℕ) × List (ℚ × ℚ) × ℕ × Bool) (k : ℕ) =>
      f1 (y.1, y.2.1, y.2.2.1, y.2.2.2, (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).1,
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).2.1,
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).2.2)) :=
    hf1.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
      ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))).pair
      ((Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))).pair
      ((Computable.fst.comp ((Computable.ofNat (List (ℤ × ℕ × ℕ) × M × M)).comp Computable.snd)).pair
      ((Computable.fst.comp (Computable.snd.comp
        ((Computable.ofNat (List (ℤ × ℕ × ℕ) × M × M)).comp Computable.snd))).pair
      (Computable.snd.comp (Computable.snd.comp
        ((Computable.ofNat (List (ℤ × ℕ × ℕ) × M × M)).comp Computable.snd)))))))))
  have hout : Computable₂ (fun (_ : List (ℤ × ℕ × ℕ) × List (ℚ × ℚ) × ℕ × Bool) (k : ℕ) =>
      (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).1) :=
    (Computable.fst.comp ((Computable.ofNat (List (ℤ × ℕ × ℕ) × M × M)).comp Computable.snd)).to₂
  refine ⟨fun y => (Nat.rfind (fun k =>
      f1 (y.1, y.2.1, y.2.2.1, y.2.2.2, (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).1,
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).2.1,
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).2.2))).map
      (fun k => (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).1),
    Partrec.map (Partrec.rfind hp) hout, ?_⟩
  intro l B n e hl hex
  obtain ⟨w, p, q, hok⟩ := hex
  have hdom : (Nat.rfind (fun k =>
      f1 (l, B, n, e, (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).1,
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).2.1,
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).2.2))).Dom := by
    refine Nat.rfind_dom.mpr ⟨Encodable.encode ((w, p, q) : List (ℤ × ℕ × ℕ) × M × M), ?_, ?_⟩
    · obtain ⟨b, hb, hbiff⟩ := h1s l B n e w p q hl
      have hbt : b = true := hbiff.mpr hok
      rw [Denumerable.ofNat_encode]
      rw [← hbt]
      exact hb
    · intro m _
      obtain ⟨b, hb, _⟩ := h1s l B n e (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) m).1
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) m).2.1
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) m).2.2 hl
      exact Part.dom_iff_mem.mpr ⟨b, hb⟩
  have hn := Part.get_mem hdom
  have htrue := Nat.rfind_spec hn
  obtain ⟨z, hz⟩ : ∃ z : List (ℤ × ℕ × ℕ) × M × M, z = Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M)
      ((Nat.rfind (fun k =>
      f1 (l, B, n, e, (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).1,
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).2.1,
        (Denumerable.ofNat (List (ℤ × ℕ × ℕ) × M × M) k).2.2))).get hdom) := ⟨_, rfl⟩
  rw [← hz] at htrue
  obtain ⟨b, hb, hbiff⟩ := h1s l B n e z.1 z.2.1 z.2.2 hl
  have hokz : ok l B n e z.1 z.2.1 z.2.2 := hbiff.mp (Part.mem_unique hb htrue)
  refine ⟨z.1, Part.mem_map_iff _ |>.mpr ⟨_, hn, by rw [hz]⟩, ?_⟩
  obtain ⟨hone, hbad, hdeg, hiso, hbal⟩ := hokz
  have htr := h2 l z.1 z.2.1 z.2.2 hl.1 hone.1 hiso
  exact ⟨hone, hbad, hdeg, htr.1, fun he => htr.2 B (hbal he)⟩
