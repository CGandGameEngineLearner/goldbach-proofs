import Mathlib

/-!
# Task L-center-manuscripts-subring-residues-from-certificates

Source of the statement: Taoyu Zhu, Hilbert tenth problem in two variables: number fields and
finitely generated subrings, Section 7. The proof uses Mathlib only. I wrote it for this file.

Steps of the proof.
1. The first given function gives a multiplier `c`. A search with `Nat.rfind` over the codes of
   all tables finds a table that the given verifier accepts. The second hypothesis says that
   such a table exists, thus the search stops.
2. Each entry of a legal table is in the subring `R`, because it is an integer combination of
   products of generators.
3. Each element of `R` is congruent to an entry of the table modulo `c * O`. The proof is an
   induction on the generation of `R`: the generators, 0 and 1 are covered by the table, and
   the table is closed under sum, product and negative modulo `c * O`. Integers are covered by
   an induction on the integer.
4. The other direction uses that `c * O` is in `R`. The separation of the entries is the third
   condition of a closed table.
-/

namespace SubringResiduesFromCertificatesAux

/-- A legal expression has its value in the subring of the generators. -/
theorem evalT_mem {K : Type} [Field K] (G : Set K) (g : List K) (hg : ∀ x ∈ g, x ∈ G)
    (t : List (ℤ × List ℕ)) (ht : ∀ τ ∈ t, ∀ i ∈ τ.2, i < g.length) :
    (t.map (fun τ => (τ.1 : K) * (τ.2.map (fun i => g.getD i 0)).prod)).sum ∈
      Algebra.adjoin ℤ G := by
  refine list_sum_mem ?_
  intro y hy
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hy
  refine mul_mem (intCast_mem _ _) (list_prod_mem ?_)
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  have hlt := ht τ hτ i hi
  refine Algebra.subset_adjoin (hg _ ?_)
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

/-- A table that is closed modulo `c * O` covers the subring of the generators. -/
theorem cover {K : Type} [Field K] (G : Set K) (O : Subalgebra ℤ K)
    (hGO : Algebra.adjoin ℤ G ≤ O) (c : K) (hc : c ≠ 0) (hcO : c ∈ O) (w : List K)
    (hw : ∀ r ∈ w, r ∈ Algebra.adjoin ℤ G)
    (h0 : ∃ r ∈ w, (0 - r) / c ∈ O) (h1 : ∃ r ∈ w, (1 - r) / c ∈ O)
    (hG : ∀ x ∈ G, ∃ r ∈ w, (x - r) / c ∈ O)
    (hneg : ∀ x ∈ w, ∃ r ∈ w, (-x - r) / c ∈ O)
    (hpm : ∀ x ∈ w, ∀ y ∈ w, (∃ r ∈ w, (x + y - r) / c ∈ O) ∧ (∃ r ∈ w, (x * y - r) / c ∈ O)) :
    ∀ x ∈ Algebra.adjoin ℤ G, ∃ r ∈ w, (x - r) / c ∈ O := by
  have hadd : ∀ x y : K, (∃ r ∈ w, (x - r) / c ∈ O) → (∃ r ∈ w, (y - r) / c ∈ O) →
      ∃ r ∈ w, (x + y - r) / c ∈ O := by
    rintro x y ⟨r, hr, hxr⟩ ⟨r', hr', hyr⟩
    obtain ⟨r'', hr'', h3⟩ := (hpm r hr r' hr').1
    refine ⟨r'', hr'', ?_⟩
    have e : (x + y - r'') / c = (x - r) / c + (y - r') / c + (r + r' - r'') / c := by ring
    rw [e]
    exact O.add_mem (O.add_mem hxr hyr) h3
  have hmul : ∀ x y : K, (∃ r ∈ w, (x - r) / c ∈ O) → (∃ r ∈ w, (y - r) / c ∈ O) →
      ∃ r ∈ w, (x * y - r) / c ∈ O := by
    rintro x y ⟨r, hr, hxr⟩ ⟨r', hr', hyr⟩
    obtain ⟨r'', hr'', h3⟩ := (hpm r hr r' hr').2
    refine ⟨r'', hr'', ?_⟩
    have e : (x * y - r'') / c = (r * r' - r'') / c + r * ((y - r') / c) + r' * ((x - r) / c) +
        c * ((x - r) / c) * ((y - r') / c) := by
      field_simp
      ring
    rw [e]
    exact O.add_mem (O.add_mem (O.add_mem h3 (O.mul_mem (hGO (hw r hr)) hyr))
      (O.mul_mem (hGO (hw r' hr')) hxr)) (O.mul_mem (O.mul_mem hcO hxr) hyr)
  have hneg' : ∀ x : K, (∃ r ∈ w, (x - r) / c ∈ O) → ∃ r ∈ w, (-x - r) / c ∈ O := by
    rintro x ⟨r, hr, hxr⟩
    obtain ⟨r'', hr'', h3⟩ := hneg r hr
    refine ⟨r'', hr'', ?_⟩
    have e : (-x - r'') / c = (-r - r'') / c - (x - r) / c := by ring
    rw [e]
    exact O.sub_mem h3 hxr
  have hint : ∀ n : ℤ, ∃ r ∈ w, ((n : K) - r) / c ∈ O := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      rw [Int.cast_zero]
      exact h0
    | succ i ih =>
      rw [Int.cast_add, Int.cast_one]
      exact hadd _ _ ih h1
    | pred i ih =>
      rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
      exact hadd _ _ ih (hneg' _ h1)
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap r =>
    rw [eq_intCast (algebraMap ℤ K) r]
    exact hint r
  | add x y _ _ ihx ihy => exact hadd x y ihx ihy
  | mul x y _ _ ihx ihy => exact hmul x y ihx ihy

end SubringResiduesFromCertificatesAux

theorem Conjectures.CenterManuscripts.SubringResiduesFromCertificates : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; let eqc := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (c : ℕ) (x y : K) => (x-y)/(c : K) ∈ O a s; let closed := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (c : ℕ) (v : List T) => let w := v.map (evalT a s); let hit := fun x => ∃ r ∈ w, eqc a s c x r; (∀ t ∈ v, legal s t) ∧ w.Nodup ∧ (∀ x ∈ w, ∀ y ∈ w, eqc a s c x y → x = y) ∧ hit 0 ∧ hit 1 ∧ (∀ x ∈ s.map (val a), hit x) ∧ (∀ x ∈ w, hit (-x)) ∧ ∀ x ∈ w, ∀ y ∈ w, hit (x+y) ∧ hit (x*y); (∃ f : A × B →. ℕ, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∃ c ∈ f (l,s), 0 < c ∧ ∀ x ∈ O a s, (c : K)*x ∈ R a s) → (∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : ℕ, 0 < c → ∃ v : List T, closed a s c v) → (∃ f : A × B × ℕ × List T →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ c : ℕ, 0 < c → ∀ v : List T, ∃ b ∈ f (l,s,c,v), (b = true ↔ closed a s c v)) → (∃ f : A × B →. (ℕ × List T), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∃ p ∈ f (l,s), let c := (p.1 : K); let w := p.2.map (evalT a s); 0 < p.1 ∧ (∀ t ∈ p.2, legal s t) ∧ w.Nodup ∧ (∀ z ∈ O a s, c*z ∈ R a s) ∧ (∀ x : K, x ∈ R a s ↔ ∃ r ∈ w, ∃ z ∈ O a s, x = r+c*z) ∧ ∀ r ∈ w, ∀ t ∈ w, (∃ z ∈ O a s, r-t = c*z) → r = t)) := by
  classical
  intro A P pol valid val Z B T S R O evalT legal eqc closed h1 h2 h3
  obtain ⟨f1, hf1, h1s⟩ := h1
  obtain ⟨f3, hf3, h3s⟩ := h3
  have hp : Partrec₂ (fun (y : (A × B) × ℕ) (n : ℕ) =>
      f3 (y.1.1, y.1.2, y.2, Denumerable.ofNat (List T) n)) :=
    hf3.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.snd.comp Computable.fst).pair
      ((Computable.ofNat (List T)).comp Computable.snd))))
  have hr : Partrec (fun y : (A × B) × ℕ => Nat.rfind (fun n =>
      f3 (y.1.1, y.1.2, y.2, Denumerable.ofNat (List T) n))) := Partrec.rfind hp
  have hout : Computable₂ (fun (y : (A × B) × ℕ) (n : ℕ) =>
      ((y.2, Denumerable.ofNat (List T) n) : ℕ × List T)) :=
    ((Computable.snd.comp Computable.fst).pair
      ((Computable.ofNat (List T)).comp Computable.snd)).to₂
  have hm : Partrec₂ (fun (x : A × B) (c : ℕ) => (Nat.rfind (fun n =>
      f3 (x.1, x.2, c, Denumerable.ofNat (List T) n))).map
      (fun n => ((c, Denumerable.ofNat (List T) n) : ℕ × List T))) := Partrec.map hr hout
  refine ⟨fun x => (f1 x).bind fun c => (Nat.rfind (fun n =>
      f3 (x.1, x.2, c, Denumerable.ofNat (List T) n))).map
      (fun n => ((c, Denumerable.ofNat (List T) n) : ℕ × List T)), Partrec.bind hf1 hm, ?_⟩
  intro K _ _ a l hval s hgen
  obtain ⟨c, hc, hcpos, hcond⟩ := h1s K a l hval s hgen
  obtain ⟨v, hv⟩ := h2 K a l hval s hgen c hcpos
  have hdom : (Nat.rfind (fun n => f3 (l, s, c, Denumerable.ofNat (List T) n))).Dom := by
    refine Nat.rfind_dom.mpr ⟨Encodable.encode v, ?_, ?_⟩
    · obtain ⟨b, hb, hbiff⟩ := h3s K a l hval s hgen c hcpos v
      have hbt : b = true := hbiff.mpr hv
      rw [Denumerable.ofNat_encode]
      rw [← hbt]
      exact hb
    · intro m _
      obtain ⟨b, hb, _⟩ := h3s K a l hval s hgen c hcpos (Denumerable.ofNat (List T) m)
      exact Part.dom_iff_mem.mpr ⟨b, hb⟩
  have hn := Part.get_mem hdom
  have htrue := Nat.rfind_spec hn
  obtain ⟨b, hb, hbiff⟩ := h3s K a l hval s hgen c hcpos
    (Denumerable.ofNat (List T) ((Nat.rfind (fun n =>
      f3 (l, s, c, Denumerable.ofNat (List T) n))).get hdom))
  have hcl : closed a s c (Denumerable.ofNat (List T) ((Nat.rfind (fun n =>
      f3 (l, s, c, Denumerable.ofNat (List T) n))).get hdom)) :=
    hbiff.mp (Part.mem_unique hb htrue)
  obtain ⟨v', hv'⟩ : ∃ v' : List T, v' = Denumerable.ofNat (List T) ((Nat.rfind (fun n =>
      f3 (l, s, c, Denumerable.ofNat (List T) n))).get hdom) := ⟨_, rfl⟩
  rw [← hv'] at hcl
  refine ⟨(c, v'), Part.mem_bind hc (Part.mem_map_iff _ |>.mpr ⟨_, hn, by rw [hv']⟩), ?_⟩
  obtain ⟨hleg, hnd, hsep, h0, h1', hG, hneg, hpm⟩ := hcl
  have hcK : (c : K) ≠ 0 := by exact_mod_cast hcpos.ne'
  have hRO : R a s ≤ O a s := Algebra.adjoin_mono Set.subset_union_left
  have hw : ∀ r ∈ v'.map (evalT a s), r ∈ R a s := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact SubringResiduesFromCertificatesAux.evalT_mem (S a s) (s.map (val a))
      (fun x hx => Finset.mem_coe.mpr (List.mem_toFinset.mpr hx)) t
      (fun τ hτ i hi => by rw [List.length_map]; exact hleg t ht τ hτ i hi)
  have hcov := SubringResiduesFromCertificatesAux.cover (S a s) (O a s) hRO (c : K) hcK
    (natCast_mem _ c) (v'.map (evalT a s)) hw h0 h1'
    (fun x hx => hG x (List.mem_toFinset.mp (Finset.mem_coe.mp hx))) hneg hpm
  refine ⟨hcpos, hleg, hnd, hcond, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨r, hr, hxr⟩ := hcov x hx
      refine ⟨r, hr, (x - r) / (c : K), hxr, ?_⟩
      field_simp
      ring
    · rintro ⟨r, hr, z, hz, rfl⟩
      exact (R a s).add_mem (hw r hr) (hcond z hz)
  · rintro r hr t ht ⟨z, hz, hrt⟩
    refine hsep r hr t ht ?_
    show (r - t) / (c : K) ∈ O a s
    rw [hrt, mul_div_cancel_left₀ _ hcK]
    exact hz
