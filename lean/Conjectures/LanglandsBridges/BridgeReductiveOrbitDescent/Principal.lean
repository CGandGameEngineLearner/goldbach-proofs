import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.Defs

/- Adapted from @lucifer-st's verified BridgeTupleOrbitPrincipalOpen, commit 1755afb546.
   The tuple is arbitrary here and only the acting subgroup needs defining equations. -/

private theorem openSetTuple : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    let val := fun (g : Mˣ) (p : MvPolynomial (Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => g.val t.1 t.2) p
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * (A i) * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    let cl := fun (K : Subgroup Mˣ) (B : Fin m → M) =>
      ∀ f, (∀ g : K, ev (conj g.val) f = 0) → ev B f = 0
    ∀ K : Subgroup Mˣ,
      (∀ g : Mˣ, (∀ p, (∀ u : K, val u.val p = 0) → val g p = 0) → g ∈ K) →
      ∃ f, ev (conj 1) f ≠ 0 ∧ ∀ B, cl K B → ev B f ≠ 0 → ∃ g : K, conj g.val = B) := by
  classical
  intro k _ _ _ n m M val A conj ev cl K hK
  let σ := Bool × Fin n × Fin n
  let τ := Fin m × Fin n × Fin n
  let P := MvPolynomial τ k
  let Q := MvPolynomial σ k
  let X := fun (g : Mˣ) (i : σ) => (if i.1 then g else g⁻¹).val i.2.1 i.2.2
  let L (z : σ → k) (b : Bool) : M := Matrix.of fun i j => z (b,i,j)
  let D (z : σ → k) (i : Fin m) := L z true * (A i) * L z false
  let co (B : Fin m → M) (i : τ) := B i.1 i.2.1 i.2.2
  let pt (B : Fin m → M) : PrimeSpectrum P :=
    ⟨RingHom.ker (MvPolynomial.eval (co B)), RingHom.ker_isPrime _⟩
  have pm (B : Fin m → M) (f : P) : f ∈ (pt B).asIdeal ↔ ev B f = 0 := Iff.rfl
  have DX (g : Mˣ) : D (X g) = conj g := rfl
  let Z : Set Q := {p | ∀ g : K, MvPolynomial.eval (X g.val) p = 0}
  let t : P →ₐ[k] Q := MvPolynomial.aeval (fun i : τ =>
    ∑ l : Fin n, (∑ j : Fin n,
      (MvPolynomial.X (true,i.2.1,j) : Q) * MvPolynomial.C ((A i.1) j l)) *
        MvPolynomial.X (false,l,i.2.2))
  have ht (z : σ → k) (p : P) : MvPolynomial.eval z (t p) = ev (D z) p := by
    have h : (MvPolynomial.aeval (R := k) z).comp t = MvPolynomial.aeval (co (D z)) := by
      ext i
      simp [t,co,D,L,map_sum]
      rfl
    exact DFunLike.congr_fun h p
  let T := PrimeSpectrum.comap t.toRingHom '' PrimeSpectrum.zeroLocus Z
  have con : Topology.IsConstructible T := by
    have fp : t.toRingHom.FinitePresentation := by
      apply RingHom.FinitePresentation.of_finiteType.mp
      apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k P)
      have he : t.toRingHom.comp (algebraMap k P) = algebraMap k Q :=
        RingHom.ext (fun x => t.commutes x)
      rw [he]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact PrimeSpectrum.isConstructible_comap_image fp
      ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
        (PrimeSpectrum.isClosed_zeroLocus Z).isOpen_compl).of_compl
  have inside (g : K) : pt (conj g.val) ∈ T := by
    let y : PrimeSpectrum Q := ⟨RingHom.ker (MvPolynomial.eval (X g.val)), RingHom.ker_isPrime _⟩
    refine ⟨y,fun p hp => hp g,?_⟩
    apply PrimeSpectrum.ext
    ext p
    change MvPolynomial.eval (X g.val) (t p) = 0 ↔ ev (conj g.val) p = 0
    rw [ht,DX]
  have lift (B : Fin m → M) (hb : pt B ∈ T) : ∃ g : K, conj g.val = B := by
    obtain ⟨p,hp,hpb⟩ := hb
    obtain ⟨q,hq,hpq⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    obtain ⟨z,hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hq
    have van (f : Q) (hf : f ∈ p.asIdeal) : MvPolynomial.eval z f = 0 := by
      have hm := hpq hf
      rw [hz,MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
      exact hm
    have zero (f : Q) (hf : ∀ g : K, MvPolynomial.eval (X g.val) f = 0) :
        MvPolynomial.eval z f = 0 := van f (hp hf)
    have inv (b : Bool) : L z b * L z (!b) = 1 := by
      ext i j
      let f : Q := (∑ l : Fin n, MvPolynomial.X (b,i,l) * MvPolynomial.X (!b,l,j)) -
        MvPolynomial.C ((1 : M) i j)
      have calc' (w : σ → k) : MvPolynomial.eval w f = (L w b * L w (!b)) i j - (1 : M) i j := by
        simp [f,L]
        rfl
      apply sub_eq_zero.mp
      rw [← calc']
      apply zero
      intro g
      rw [calc']
      cases b
      · change ((g.val⁻¹).val * g.val.val) i j - _ = _
        rw [Units.inv_mul,sub_self]
      · change (g.val.val * (g.val⁻¹).val) i j - _ = _
        rw [Units.mul_inv,sub_self]
    let g : Mˣ := ⟨L z true,L z false,inv true,inv false⟩
    have hkg : g ∈ K := by
      apply hK
      intro f hf
      let r := MvPolynomial.rename (R := k) (fun i : Fin n × Fin n => (true,i.1,i.2) : Fin n × Fin n → σ)
      have e (w : σ → k) : MvPolynomial.eval w (r f) =
          MvPolynomial.eval (fun i : Fin n × Fin n => w (true,i.1,i.2)) f := by
        simp [r,MvPolynomial.eval_rename]
        rfl
      change MvPolynomial.eval (fun i : Fin n × Fin n => z (true,i.1,i.2)) f = 0
      rw [← e]
      apply zero
      intro u
      rw [e]
      exact hf u
    refine ⟨⟨g,hkg⟩,?_⟩
    change D z = B
    funext i
    ext l j
    let f : P := MvPolynomial.X (i,l,j) - MvPolynomial.C (B i l j)
    have hf : f ∈ (PrimeSpectrum.comap t.toRingHom p).asIdeal := by
      rw [hpb,pm]
      simp [f,ev]
    have h := van (t f) hf
    rw [ht] at h
    simpa [ev,f,sub_eq_zero] using h
  have evmul (B) (x y : P) : ev B (x*y) = ev B x * ev B y := map_mul (MvPolynomial.eval (co B)) x y
  let good := fun (s : Set (PrimeSpectrum P)) => ∀ f : P, (∃ g : K, ev (conj g.val) f ≠ 0) →
    ∃ h : P, (∃ g : K, ev (conj g.val) h ≠ 0) ∧
    (∀ B : Fin m → M, ev B h ≠ 0 → ev B f ≠ 0) ∧
    ∀ B C : Fin m → M, cl K B → cl K C → ev B h ≠ 0 → ev C h ≠ 0 →
      (pt B ∈ s ↔ pt C ∈ s)
  have goodAll (S : Set (PrimeSpectrum P)) (hcS : Topology.IsConstructible S) : good S := by
    induction hcS using Topology.IsConstructible.empty_union_induction with
    | open_retrocompact s ho _ =>
      intro f hf
      by_cases hh : ∃ B, cl K B ∧ ev B f ≠ 0 ∧ pt B ∈ s
      · obtain ⟨B,hb,hf',hb'⟩ := hh
        obtain ⟨_,⟨p,rfl⟩,hp,hs⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp ho (pt B) hb'
        have hpos : ev B p ≠ 0 := hp
        refine ⟨f*p,?_,fun C h => left_ne_zero_of_mul (by rw [← evmul];exact h),?_⟩
        · by_contra! h
          exact (mul_ne_zero hf' hpos) ((evmul B f p).symm.trans (hb _ h))
        · intro C D _ _ hc hd
          exact iff_of_true (hs (show ev C p ≠ 0 from right_ne_zero_of_mul
            (by rw [← evmul];exact hc))) (hs (show ev D p ≠ 0 from right_ne_zero_of_mul
            (by rw [← evmul];exact hd)))
      · exact ⟨f,hf,fun _ h => h,fun B C hb hc hB hC =>
          iff_of_false (fun h => hh ⟨B,hb,hB,h⟩) (fun h => hh ⟨C,hc,hC,h⟩)⟩
    | union s _ u _ ih jh =>
      intro f hf
      obtain ⟨g,hg,sg,sb⟩ := ih f hf
      obtain ⟨h,hg',tg,tb⟩ := jh g hg
      refine ⟨h,hg',fun B hb => sg B (tg B hb),?_⟩
      intro B C hb hc hB hC
      exact or_congr (sb B C hb hc (tg B hB) (tg C hC)) (tb B C hb hc hB hC)
    | compl s _ ih =>
      intro f hf
      obtain ⟨g,hg,sg,sb⟩ := ih f hf
      exact ⟨g,hg,sg,fun B C hb hc hB hC => not_congr (sb B C hb hc hB hC)⟩
  obtain ⟨f,⟨g,hg⟩,_,he⟩ := goodAll T con 1 ⟨1,by simp [ev]⟩
  have goodf (B) (hb : cl K B) (hf : ev B f ≠ 0) : ∃ u : K, conj u.val = B :=
    lift B ((he _ _ hb (fun _ h => h g) hf hg).mpr (inside g))
  let act (B : Fin m → M) := fun i => g.val.val * B i * (g.val⁻¹).val
  let subst : P →ₐ[k] P := MvPolynomial.aeval (fun i : τ =>
    ∑ l : Fin n, (∑ j : Fin n, MvPolynomial.C (g.val.val i.2.1 j) *
      (MvPolynomial.X (i.1,j,l) : P)) * MvPolynomial.C ((g.val⁻¹).val l i.2.2))
  have hs (B : Fin m → M) (p : P) : ev B (subst p) = ev (act B) p := by
    have h : (MvPolynomial.aeval (R := k) (co B)).comp subst = MvPolynomial.aeval (co (act B)) := by
      ext i
      simp [subst,co,act,map_sum]
      rfl
    exact DFunLike.congr_fun h p
  have ac (u : Mˣ) : act (conj u) = conj (g.val * u) := by
    funext i
    simp [act,conj,mul_assoc]
  refine ⟨subst f,by rw [hs,ac,mul_one]; exact hg,?_⟩
  intro B hb hn
  have hc : cl K (act B) := by
    intro p hp
    rw [← hs]
    apply hb
    intro u
    rw [hs,ac]
    exact hp (g*u)
  rw [hs] at hn
  obtain ⟨u,hu⟩ := goodf _ hc hn
  refine ⟨g⁻¹*u,?_⟩
  apply_fun act
  · rw [ac,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_left,hu]
  · intro Y Z eq
    funext i
    have h := congrArg (fun B : Fin m → M => (g.val⁻¹).val * B i * g.val.val) eq
    simpa [act,mul_assoc,← mul_assoc (g.val⁻¹).val g.val.val] using h

namespace ODesc
open MvPolynomial
theorem principal {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (H : Subgroup (Mat k n)ˣ) {m : ℕ}
    (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (A : Fin m → Mat k n) :
    ∃ p : MvPolynomial (TX n m) k, eval (tup A) p ≠ 0 ∧
      ∀ B : Fin m → Mat k n, Zcl (orb H A) (tup B) → eval (tup B) p ≠ 0 → tup B ∈ orb H A := by
  obtain ⟨p, hp, h⟩ := openSetTuple k n m A H (by
    intro g hg
    apply hc
    intro p hp
    apply hg
    intro u
    exact hp _ ⟨u,rfl⟩)
  refine ⟨p, ?_, ?_⟩
  · change eval (fun t : TX n m => A t.1 t.2.1 t.2.2) p ≠ 0
    simpa using hp
  intro B hb hne
  obtain ⟨g, rfl⟩ := h B (by
    intro f hf
    apply hb f
    rintro _ ⟨u,rfl⟩
    exact hf u) hne
  exact ⟨g,rfl⟩
end ODesc
