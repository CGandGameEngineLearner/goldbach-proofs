-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.TorusConj.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 2775dd00747cbbb6c27abf6953790f91a4a91905f822c0dc9141ef016da9d2e6.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootDatumMatchD

namespace V4UMPA
noncomputable section
open MvPolynomial ResearchSupport.Defs.Ramanujan.PinOnlyC3

/-- Linear independence of integer powers on an infinite field. -/
lemma laurent_coeff_zero {E : Type} [Field E] [Infinite E] (S : Finset ℤ) (a : ℤ → E)
    (h : ∀ s : Eˣ, ∑ d ∈ S, a d * (s : E) ^ d = 0) : ∀ d ∈ S, a d = 0 := by
  classical
  by_cases hS : S.Nonempty
  · let m : ℤ := S.min' hS
    let Q : Polynomial E := ∑ d ∈ S, Polynomial.monomial (d - m).toNat (a d)
    have hQ : Q = 0 := by
      have hinf : Set.Infinite {x : E | x ≠ 0} := by
        convert (Set.infinite_univ (α := E)).sdiff (Set.finite_singleton 0) using 1
        ext x; simp
      by_contra hne
      obtain ⟨x, hx0, hxnot⟩ := hinf.exists_notMem_finset Q.roots.toFinset
      have hev : Q.eval x = 0 := by
        have hsum : ∀ (u : Finset ℤ) (f : ℤ → Polynomial E),
            (∑ d ∈ u, f d).eval x = ∑ d ∈ u, (f d).eval x := fun u f => by
          induction u using Finset.induction_on with
          | empty => simp
          | insert b u hb ih => rw [Finset.sum_insert hb, Polynomial.eval_add, ih, Finset.sum_insert hb]
        rw [show Q.eval x = ∑ d ∈ S, a d * x ^ (d - m).toNat by
          dsimp only [Q]; rw [hsum]
          exact Finset.sum_congr rfl fun d _ => by simp [Polynomial.eval_monomial]]
        have hm := congrArg (· * x ^ (-m)) (h (Units.mk0 x hx0))
        rw [zero_mul, Finset.sum_mul] at hm
        rw [← hm]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : 0 ≤ d - m := sub_nonneg.mpr (S.min'_le d hd)
        change a d * x ^ (d - m).toNat = a d * x ^ d * x ^ (-m)
        rw [mul_assoc, ← zpow_add₀ hx0, show d + -m = ((d - m).toNat : ℤ) by omega, zpow_natCast]
      exact hxnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hev))
    intro d hd
    have hsum_c : ∀ (u : Finset ℤ) (f : ℤ → Polynomial E) (k : ℕ),
        (∑ e ∈ u, f e).coeff k = ∑ e ∈ u, (f e).coeff k := fun u f k => by
      induction u using Finset.induction_on with
      | empty => simp
      | insert b u hb ih => rw [Finset.sum_insert hb, Polynomial.coeff_add, ih, Finset.sum_insert hb]
    have hc := congrArg (fun p : Polynomial E => p.coeff (d - m).toNat) hQ
    rw [Polynomial.coeff_zero] at hc
    dsimp only [Q] at hc
    rw [hsum_c, Finset.sum_eq_single d] at hc
    · simpa [Polynomial.coeff_monomial] using hc
    · intro e he hne
      have hd0 : 0 ≤ d - m := sub_nonneg.mpr (S.min'_le d hd)
      have he0 : 0 ≤ e - m := sub_nonneg.mpr (S.min'_le e he)
      have hne' : (e - m).toNat ≠ (d - m).toNat := fun h1 => hne (by omega)
      simp [Polynomial.coeff_monomial, hne']
    · intro hm; exact (hm hd).elim
  · intro d hd; exact (hS ⟨d, hd⟩).elim

/-- Any algebraic (Laurent-polynomial) representation of `Eˣ` in `GL_m(E)` is diagonalizable. -/
theorem laurent_diag_rep {E : Type} [Field E] [Infinite E] {m : ℕ}
    (f : Eˣ →* (Matrix (Fin m) (Fin m) E)ˣ)
    (hL : ∀ i j : Fin m, ∃ (S : Finset ℤ) (c : ℤ → E),
      ∀ s : Eˣ, (f s).val i j = ∑ d ∈ S, c d * (s : E) ^ d) :
    ∃ (b : (Matrix (Fin m) (Fin m) E)ˣ) (w' : Fin m → ℤ),
      ∀ s : Eˣ, b⁻¹ * f s * b = diagUnit (fun i => s ^ w' i) := by
  classical
  choose Sf cf hcf using hL
  let S : Finset ℤ := Finset.univ.biUnion fun p : Fin m × Fin m => Sf p.1 p.2
  let c : Fin m → Fin m → ℤ → E := fun i j d => if d ∈ Sf i j then cf i j d else 0
  let P : ℤ → Matrix (Fin m) (Fin m) E := fun d => Matrix.of fun i j => c i j d
  have hf_eq : ∀ s : Eˣ, (f s).val = ∑ d ∈ S, (s : E) ^ d • P d := fun s => by
    apply Matrix.ext; intro i j
    rw [hcf i j s, Matrix.sum_apply]
    have hsub : Sf i j ⊆ S := Finset.subset_biUnion_of_mem
      (fun p : Fin m × Fin m => Sf p.1 p.2) (Finset.mem_univ (i, j))
    rw [← Finset.sum_subset hsub (fun d _ hd => by simp [P, c, hd])]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp [P, c, hd, mul_comm]
  have hP_sum : ∑ d ∈ S, P d = 1 := by
    have h := hf_eq 1
    simpa [map_one] using h.symm
  have hP_mul : ∀ d ∈ S, ∀ e ∈ S, P d * P e = if d = e then P d else 0 := by
    intro d hd e he
    apply Matrix.ext; intro i j
    have hst : ∀ s t : Eˣ,
        ∑ d' ∈ S, (∑ e' ∈ S, ((P d' * P e') i j) * (t : E) ^ e') * (s : E) ^ d' =
        ∑ d' ∈ S, (P d' i j * (t : E) ^ d') * (s : E) ^ d' := by
      intro s t
      have hm := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j)
        (show (f s).val * (f t).val = (f (s * t)).val from congrArg Units.val (map_mul f s t).symm)
      rw [hf_eq s, hf_eq t, hf_eq (s * t)] at hm
      rw [Finset.sum_mul] at hm
      have hL' : ((∑ d' ∈ S, (s : E) ^ d' • P d' * ∑ e' ∈ S, (t : E) ^ e' • P e') i j) =
          ∑ d' ∈ S, (∑ e' ∈ S, (P d' * P e') i j * (t : E) ^ e') * (s : E) ^ d' := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum, Matrix.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e' _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; ring
      have hR' : ((∑ d' ∈ S, ((s * t : Eˣ) : E) ^ d' • P d') i j) =
          ∑ d' ∈ S, (P d' i j * (t : E) ^ d') * (s : E) ^ d' := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun d' _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Units.val_mul, mul_zpow]; ring
      exact hL'.symm.trans (hm.trans hR')
    have ht_eq : ∀ t : Eˣ,
        ∑ e' ∈ S, (P d * P e') i j * (t : E) ^ e' = P d i j * (t : E) ^ d := fun t => by
      have h0 : ∀ s : Eˣ,
          ∑ d' ∈ S, ((∑ e' ∈ S, (P d' * P e') i j * (t : E) ^ e') - P d' i j * (t : E) ^ d') *
            (s : E) ^ d' = 0 := fun s => by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hst s t, sub_self]
      exact sub_eq_zero.mp (laurent_coeff_zero S _ h0 d hd)
    have h0' : ∀ t : Eˣ,
        ∑ e' ∈ S, ((P d * P e') i j - (if d = e' then P d i j else 0)) * (t : E) ^ e' = 0 := fun t => by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ht_eq t]
      rw [Finset.sum_eq_single d (fun e' _ hne => by simp [Ne.symm hne]) (fun hm => (hm hd).elim)]
      simp
    have := laurent_coeff_zero S _ h0' e he
    by_cases hde : d = e
    · subst hde; simpa using sub_eq_zero.mp this
    · simpa [hde] using sub_eq_zero.mp this
  let V : ℤ → Submodule E (Fin m → E) := fun d => LinearMap.range (Matrix.toLin' (P d))
  let idx := Σ d : S, Module.Basis.ofVectorSpaceIndex E (V d.val)
  let ev : idx → (Fin m → E) := fun ⟨d, j⟩ => (Module.Basis.ofVectorSpace E (V d.val) j).val
  have hli : LinearIndependent E ev := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨d₀, j₀⟩
    have happ := congrArg (Matrix.toLin' (P d₀.val)) hg
    rw [map_sum, map_zero] at happ
    have hterm : ∀ p : idx, Matrix.toLin' (P d₀.val) (g p • ev p) =
        if p.1 = d₀ then g p • ev p else 0 := fun ⟨d, j⟩ => by
      rw [map_smul]
      obtain ⟨v, hv⟩ := (Module.Basis.ofVectorSpace E (V d.val) j).2
      change g ⟨d, j⟩ • Matrix.toLin' (P d₀.val) (Module.Basis.ofVectorSpace E (V d.val) j).val = _
      rw [← hv, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP_mul d₀.val d₀.2 d.val d.2]
      by_cases hdd : d = d₀
      · subst hdd; simp [ev, hv]
      · have hne : d₀.val ≠ d.val := fun h => hdd (Subtype.ext h.symm)
        simp [hdd, hne]
    simp_rw [hterm] at happ
    have hsum_d : ∑ j : Module.Basis.ofVectorSpaceIndex E (V d₀.val),
        g ⟨d₀, j⟩ • Module.Basis.ofVectorSpace E (V d₀.val) j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have h1 : ∑ p : idx, (if p.1 = d₀ then g p • ev p else 0) =
          ∑ j : Module.Basis.ofVectorSpaceIndex E (V d₀.val), g ⟨d₀, j⟩ • ev ⟨d₀, j⟩ := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single d₀]
        · simp
        · intro d _ hne; exact Finset.sum_eq_zero fun j _ => by simp [hne]
        · intro hm; exact (hm (Finset.mem_univ d₀)).elim
      rw [show (∑ i, ((g ⟨d₀, i⟩ • Module.Basis.ofVectorSpace E (V d₀.val) i : V d₀.val) : Fin m → E)) =
        ∑ j, g ⟨d₀, j⟩ • ev ⟨d₀, j⟩ from Finset.sum_congr rfl fun j _ => rfl, ← h1]
      exact happ
    exact Fintype.linearIndependent_iff.mp (Module.Basis.ofVectorSpace E (V d₀.val)).linearIndependent
      (fun j => g ⟨d₀, j⟩) hsum_d j₀
  have hsp : ⊤ ≤ Submodule.span E (Set.range ev) := by
    intro v _
    have hv : v = ∑ d ∈ S, (P d).mulVec v := by
      have h1 : (∑ d ∈ S, P d).mulVec v = v := by
        rw [hP_sum, Matrix.one_mulVec]
      calc v = (∑ d ∈ S, P d).mulVec v := h1.symm
        _ = ∑ d ∈ S, (P d).mulVec v := funext fun i => by
            rw [Finset.sum_apply]
            change (∑ x : Fin m, (∑ d ∈ S, P d) i x * v x) = ∑ d ∈ S, ∑ x : Fin m, P d i x * v x
            simp_rw [Matrix.sum_apply, Finset.sum_mul]
            exact Finset.sum_comm
    rw [hv]
    refine Submodule.sum_mem _ fun d hd => ?_
    let w : V d := ⟨Matrix.toLin' (P d) v, v, rfl⟩
    have hw : w ∈ Submodule.span E (Set.range (Module.Basis.ofVectorSpace E (V d))) := by
      rw [Module.Basis.span_eq]; trivial
    have hmap := Submodule.mem_map_of_mem (f := (V d).subtype) hw
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨⟨d, hd⟩, j⟩, rfl⟩
  let bs : Module.Basis idx E (Fin m → E) := Module.Basis.mk hli hsp
  have hcard : Fintype.card idx = m := by
    have := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fin_fun] at this; exact this.symm
  let eqv : Fin m ≃ idx := (Fintype.equivFinOfCardEq hcard).symm
  let bM : Matrix (Fin m) (Fin m) E := Matrix.of fun i j => ev (eqv j) i
  let bI : Matrix (Fin m) (Fin m) E := Matrix.of fun i j => bs.repr (Pi.single j 1) (eqv i)
  have hMI : bM * bI = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have hrep := bs.sum_repr (Pi.single j (1 : E))
    have h1 := congrFun hrep i
    rw [Finset.sum_apply] at h1
    have hpi : (Pi.single j (1 : E) : Fin m → E) i = (1 : Matrix (Fin m) (Fin m) E) i j := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]
    rw [← hpi, ← h1, ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    change ev (eqv l) i * bs.repr (Pi.single j 1) (eqv l) = bs.repr (Pi.single j 1) (eqv l) * bs (eqv l) i
    rw [show bs (eqv l) = ev (eqv l) from Module.Basis.mk_apply hli hsp (eqv l), mul_comm]
  have hIM : bI * bM = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]
    have hcol : (Finsupp.single (eqv j) (1 : E) : idx →₀ E) (eqv i) = (1 : Matrix (Fin m) (Fin m) E) i j := by
      by_cases hij : i = j
      · subst hij; simp
      · have : eqv i ≠ eqv j := fun h => hij (eqv.injective h)
        simp [Finsupp.single_eq_of_ne this, Matrix.one_apply_ne hij]
    rw [← hcol]
    have hvec : ev (eqv j) = ∑ l : Fin m, (ev (eqv j) l) • (Pi.single l (1 : E) : Fin m → E) := by
      funext l; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hbr : bs.repr (ev (eqv j)) = Finsupp.single (eqv j) 1 := by
      rw [show ev (eqv j) = bs (eqv j) from (Module.Basis.mk_apply hli hsp _).symm, bs.repr_self]
    have hsum_fp : ∀ (u : Finset (Fin m)) (g : Fin m → idx →₀ E),
        (∑ l ∈ u, g l) (eqv i) = ∑ l ∈ u, g l (eqv i) := fun u g => by
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
    have hlin : bs.repr (ev (eqv j)) (eqv i) =
        ∑ l : Fin m, bs.repr (Pi.single l 1) (eqv i) * ev (eqv j) l := by
      conv_lhs => rw [hvec]
      rw [map_sum, hsum_fp]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [← hbr, hlin]
    rfl
  let b : (Matrix (Fin m) (Fin m) E)ˣ := ⟨bM, bI, hMI, hIM⟩
  let w' : Fin m → ℤ := fun j => (eqv j).1.val
  refine ⟨b, w', fun s => ?_⟩
  apply Units.ext
  have hmul : (f s).val * bM = bM * (diagUnit (fun j => s ^ w' j)).val := by
    apply Matrix.ext; intro i j
    rw [hf_eq s, Matrix.sum_mul, Matrix.sum_apply]
    have hcol : Matrix.toLin' (P (eqv j).1.val) (ev (eqv j)) = ev (eqv j) := by
      have hm := (Module.Basis.ofVectorSpace E (V (eqv j).1.val) (eqv j).2).2
      rcases hm with ⟨v, hv⟩
      change Matrix.toLin' (P (eqv j).1.val) (ev (eqv j)) = ev (eqv j)
      have hev_eq : ev (eqv j) = (Module.Basis.ofVectorSpace E (V (eqv j).1.val) (eqv j).2).val := by
        cases eqv j; rfl
      rw [hev_eq, ← hv, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP_mul _ (eqv j).1.2 _ (eqv j).1.2]
      simp [hv]
    have hL' : ∑ d ∈ S, (((s : E) ^ d • P d) * bM) i j = (s : E) ^ w' j * ev (eqv j) i := by
      rw [Finset.sum_eq_single (eqv j).1.val]
      · simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        congr 1
        have h1 := congrFun hcol i
        change (P (eqv j).1.val * bM) i j = ev (eqv j) i
        rw [Matrix.mul_apply]; exact h1
      · intro d hd hne
        simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        obtain ⟨v, hv⟩ := (Module.Basis.ofVectorSpace E (V (eqv j).1.val) (eqv j).2).2
        have h0 : Matrix.toLin' (P d) (ev (eqv j)) = 0 := by
          have hev_eq : ev (eqv j) = (Module.Basis.ofVectorSpace E (V (eqv j).1.val) (eqv j).2).val := by
            cases eqv j; rfl
          rw [hev_eq, ← hv, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP_mul d hd _ (eqv j).1.2]
          simp [hne]
        have h1 := congrFun h0 i
        have hzero : (P d * bM) i j = 0 := by rw [Matrix.mul_apply]; exact h1
        rw [hzero, mul_zero]
      · intro hm; exact (hm (eqv j).1.2).elim
    rw [hL', show (diagUnit (fun l => s ^ w' l)).val =
      Matrix.diagonal (fun l => ((s ^ w' l : Eˣ) : E)) from rfl, Matrix.mul_diagonal]
    simp [bM, Units.val_zpow_eq_zpow_val, mul_comm]
  have h1 := congrArg (bI * ·) hmul
  rw [show bI * ((f s).val * bM) = bI * (f s).val * bM by rw [Matrix.mul_assoc],
    show bI * (bM * (diagUnit (fun j => s ^ w' j)).val) = (bI * bM) * (diagUnit (fun j => s ^ w' j)).val by
      rw [Matrix.mul_assoc], hIM, Matrix.one_mul] at h1
  exact h1

/-- Evaluating an `MvPolynomial` on Laurent-polynomial coordinates yields a `LaurentCoord`. -/
lemma laurentCoord_eval {E : Type} [Field E] {r : ℕ} {ι : Type}
    (g : ι → (Fin r → Eˣ) → E)
    (hg : ∀ i, LaurentCoord (g i)) (p : MvPolynomial ι E) :
    LaurentCoord (fun t => MvPolynomial.eval (fun i => g i t) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{0}, fun _ => c, fun t => by simp [wtEval]⟩
  | add p q ihp ihq =>
    obtain ⟨sp, cp, hcp⟩ := ihp
    obtain ⟨sq, cq, hcq⟩ := ihq
    refine ⟨sp ∪ sq, fun a => (if a ∈ sp then cp a else 0) + (if a ∈ sq then cq a else 0), fun t => ?_⟩
    dsimp only at hcp hcq ⊢; rw [map_add, hcp t, hcq t]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun a _ ha => by simp [ha])]
      exact Finset.sum_congr rfl fun a ha => by simp [ha]
    · rw [← Finset.sum_subset Finset.subset_union_right (fun a _ ha => by simp [ha])]
      exact Finset.sum_congr rfl fun a ha => by simp [ha]
  | mul_X p i ihp =>
    obtain ⟨sp, cp, hcp⟩ := ihp
    obtain ⟨si, ci, hci⟩ := hg i
    refine ⟨(sp ×ˢ si).image (fun ab => ab.1 + ab.2),
      fun c => ∑ ab ∈ (sp ×ˢ si).filter (fun ab => ab.1 + ab.2 = c), cp ab.1 * ci ab.2, fun t => ?_⟩
    dsimp only at hcp hci ⊢; rw [map_mul, MvPolynomial.eval_X, hcp t, hci t, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hwt_add : ∀ a b : Weight r, (wtEval (a + b) t : E) = (wtEval a t : E) * (wtEval b t : E) :=
      fun a b => by
        change ((∏ l, t l ^ (a l + b l) : Eˣ) : E) = ((∏ l, t l ^ a l : Eˣ) : E) * ((∏ l, t l ^ b l : Eˣ) : E)
        rw [← Units.val_mul]; congr 1
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ => zpow_add (t l) (a l) (b l)
    calc ∑ ab ∈ sp ×ˢ si, cp ab.1 * (wtEval ab.1 t : E) * (ci ab.2 * (wtEval ab.2 t : E))
        = ∑ ab ∈ sp ×ˢ si, (cp ab.1 * ci ab.2) * (wtEval (ab.1 + ab.2) t : E) :=
          Finset.sum_congr rfl fun ab _ => by rw [hwt_add]; ring
      _ = ∑ c ∈ (sp ×ˢ si).image (fun ab => ab.1 + ab.2),
            ∑ ab ∈ (sp ×ˢ si).filter (fun ab => ab.1 + ab.2 = c),
              (cp ab.1 * ci ab.2) * (wtEval (ab.1 + ab.2) t : E) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun ab hab => Finset.mem_image_of_mem _ hab)]
      _ = ∑ c ∈ (sp ×ˢ si).image (fun ab => ab.1 + ab.2),
            (∑ ab ∈ (sp ×ˢ si).filter (fun ab => ab.1 + ab.2 = c), cp ab.1 * ci ab.2) *
              (wtEval c t : E) :=
          Finset.sum_congr rfl fun c _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]

/-- Given a bi-polynomial isomorphism `φ : G₁E ≃* G₂'` between split reductive matrix models over
an algebraically closed field `E`, conjugate `φ` by some `z ∈ G₂'` so that `φ'(T₁) = T₂`, and
extract the `ℤ`-invertible change of torus coordinates `M, N` (`r₁ = r₂`, `M * N = 1`, `N * M = 1`). -/
theorem conj_torus_of_bipoly
    {E : Type} [Field E] [IsAlgClosed E] {n m r₁ r₂ : ℕ}
    (G₁E : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (w₁ : Fin n → Fin r₁ → ℤ) (R₁ : Finset ((Fin r₁ → ℤ) × (Fin r₁ → ℤ)))
    (w₂ : Fin m → Fin r₂ → ℤ) (R₂ : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hM₁ : SatakeData.model G₁E w₁ R₁)
    (hM₂ : PinBundle.Model G₂' w₂ R₂)
    (φ : G₁E ≃* G₂')
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hf_eq : ∀ (x : G₁E) i, matPt (φ x).val i = eval (matPt x.val) (f_E i))
    (hh_eq : ∀ (y : G₂') i, matPt (φ.symm y).val i = eval (matPt y.val) (h_E i)) :
    ∃ (z : (Matrix (Fin m) (Fin m) E)ˣ) (_ : z ∈ G₂')
      (hr : r₁ = r₂) (M : Matrix (Fin r₁) (Fin r₂) ℤ) (N : Matrix (Fin r₂) (Fin r₁) ℤ),
      M * N = 1 ∧ N * M = 1 ∧
      let w₁' : Fin n → Fin r₂ → ℤ := fun i a => ∑ b : Fin r₁, w₁ i b * M b a
      ∀ s : Fin r₂ → Eˣ,
        ∃ g₁ : G₁E, g₁.val = torUnit w₁' s ∧ z * (φ g₁).val * z⁻¹ = torUnit w₂ s := by
  classical
  have htor₁ : ∀ t : Fin r₁ → Eˣ, torUnit w₁ t ∈ G₁E := fun t => by
    obtain ⟨g, hg, hge⟩ := hM₁.2.2.2.2.1 t
    have : g = torUnit w₁ t := Units.ext hge; rwa [← this]
  have htor₂ : ∀ s : Fin r₂ → Eˣ, torUnit w₂ s ∈ G₂' := fun s => by
    obtain ⟨g, hg, hge⟩ := hM₂.2.2.2.2.1 s
    have : g = torUnit w₂ s := Units.ext hge; rwa [← this]
  have hmax₁ : ∀ g ∈ G₁E, (∀ t, Commute g.val (torUnit w₁ t).val) → ∃ t, g.val = (torUnit w₁ t).val :=
    hM₁.2.2.2.2.2.1
  have hmax₂ : ∀ g ∈ G₂', (∀ s, Commute g.val (torUnit w₂ s).val) → ∃ s, g.val = (torUnit w₂ s).val :=
    hM₂.2.2.2.2.2.1
  -- Step 1: Pick a separating cocharacter `v_sep` for `w₁` and diagonalize `s ↦ φ(s ^ v_sep)`.
  obtain ⟨v_sep, hv_sep⟩ := exists_sep_vec w₁
  let w_1 : Fin n → ℤ := fun i => ∑ b : Fin r₁, w₁ i b * v_sep b
  have hco_eq : ∀ s : Eˣ, torUnit w₁ (fun b => s ^ v_sep b) = diagUnit (fun i => s ^ w_1 i) := fun s => by
    apply Units.ext; apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
      congr 1
      have hp : ∀ (u : Finset (Fin r₁)) (g : Fin r₁ → ℤ), ∏ b ∈ u, s ^ g b = s ^ ∑ b ∈ u, g b :=
        fun u g => by induction u using Finset.induction_on with
        | empty => simp
        | insert b u hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, zpow_add, ih]
      have : (∏ b : Fin r₁, (s ^ v_sep b) ^ w₁ i b) = ∏ b : Fin r₁, s ^ (v_sep b * w₁ i b) :=
        Finset.prod_congr rfl fun b _ => (zpow_mul s _ _).symm
      rw [this, hp]; exact congrArg (s ^ ·) (Finset.sum_congr rfl fun b _ => mul_comm _ _)
    · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]
  let f1 : Eˣ →* (Matrix (Fin m) (Fin m) E)ˣ :=
    { toFun := fun s => (φ ⟨torUnit w₁ (fun b => s ^ v_sep b), htor₁ _⟩).val
      map_one' := by
        have h1 : (⟨torUnit w₁ (fun b => (1 : Eˣ) ^ v_sep b), htor₁ _⟩ : G₁E) = 1 :=
          Subtype.ext (Units.ext (Matrix.ext fun i j => by by_cases hij : i = j <;> simp [torUnit, diagUnit, hij]))
        rw [h1, map_one]; rfl
      map_mul' := fun s t => by
        have hm : (⟨torUnit w₁ (fun b => (s * t) ^ v_sep b), htor₁ _⟩ : G₁E) =
            ⟨torUnit w₁ (fun b => s ^ v_sep b), htor₁ _⟩ * ⟨torUnit w₁ (fun b => t ^ v_sep b), htor₁ _⟩ :=
          Subtype.ext (Units.ext (Matrix.ext fun i j => by
            by_cases hij : i = j
            · subst hij; simp only [torUnit, diagUnit, Subgroup.coe_mul, Units.val_mul,
                Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
              rw [← Units.val_mul]; congr 1
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun b _ => by rw [mul_zpow, mul_zpow]
            · simp [torUnit, diagUnit, Subgroup.coe_mul, Units.val_mul,
                Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]))
        rw [hm, map_mul]; rfl }
  have hL_f1 : ∀ i j : Fin m, ∃ (S : Finset ℤ) (c : ℤ → E),
      ∀ s : Eˣ, (f1 s).val i j = ∑ d ∈ S, c d * (s : E) ^ d := fun i j => by
    have hpt : ∀ k : Bool × Fin n × Fin n,
        LaurentCoord (fun (t : Fin 1 → Eˣ) => matPt (torUnit w₁ (fun b => t 0 ^ v_sep b)) k) := by
      rintro ⟨bl, u, v⟩
      by_cases huv : u = v
      · subst huv
        cases bl
        · refine ⟨{fun _ => -w_1 u}, fun _ => 1, fun t => ?_⟩
          have hinv : (torUnit w₁ (fun b => t 0 ^ v_sep b)).inv = (diagUnit (fun l => t 0 ^ (-w_1 l))).val := by
            rw [hco_eq (t 0)]
            have h1 : (diagUnit (fun i => t 0 ^ w_1 i))⁻¹ = diagUnit (fun l => t 0 ^ (-w_1 l)) :=
              (eq_inv_of_mul_eq_one_right (Units.ext (Matrix.ext fun a b => by
                by_cases hab : a = b
                · subst hab
                  rw [Units.val_mul, show (diagUnit (fun i => t 0 ^ w_1 i)).val * (diagUnit (fun l => t 0 ^ (-w_1 l))).val =
                    Matrix.diagonal (fun i => (t 0 ^ w_1 i : Eˣ).val * (t 0 ^ (-w_1 i) : Eˣ).val) from
                    Matrix.diagonal_mul_diagonal _ _, Matrix.diagonal_apply_eq,
                    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
                  simp
                · simp [diagUnit, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]))).symm
            exact congrArg Units.val h1
          simp only [matPt, Bool.false_eq_true, ite_false]
          rw [hinv]
          simp [diagUnit, wtEval, Units.val_zpow_eq_zpow_val, zpow_neg]
        · refine ⟨{fun _ => w_1 u}, fun _ => 1, fun t => ?_⟩
          simp [matPt, hco_eq (t 0), diagUnit, wtEval, Units.val_zpow_eq_zpow_val]
      · refine ⟨∅, fun _ => 0, fun t => ?_⟩
        cases bl
        · have hinv : (torUnit w₁ (fun b => t 0 ^ v_sep b)).inv = (diagUnit (fun l => t 0 ^ (-w_1 l))).val := by
            rw [hco_eq (t 0)]
            have h1 : (diagUnit (fun i => t 0 ^ w_1 i))⁻¹ = diagUnit (fun l => t 0 ^ (-w_1 l)) :=
              (eq_inv_of_mul_eq_one_right (Units.ext (Matrix.ext fun a b => by
                by_cases hab : a = b
                · subst hab
                  rw [Units.val_mul, show (diagUnit (fun i => t 0 ^ w_1 i)).val * (diagUnit (fun l => t 0 ^ (-w_1 l))).val =
                    Matrix.diagonal (fun i => (t 0 ^ w_1 i : Eˣ).val * (t 0 ^ (-w_1 i) : Eˣ).val) from
                    Matrix.diagonal_mul_diagonal _ _, Matrix.diagonal_apply_eq,
                    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
                  simp
                · simp [diagUnit, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]))).symm
            exact congrArg Units.val h1
          simp only [matPt, Bool.false_eq_true, ite_false]
          rw [hinv]
          simp [diagUnit, Matrix.diagonal_apply_ne _ huv]
        · simp [matPt, hco_eq (t 0), diagUnit, Matrix.diagonal_apply_ne _ huv]
    obtain ⟨S1, c1, hc1⟩ := laurentCoord_eval _ hpt (f_E (true, i, j))
    refine ⟨S1.image (fun a => a 0),
      fun d => ∑ a ∈ S1.filter (fun a => a 0 = d), c1 a, fun s => ?_⟩
    have hev := hf_eq ⟨torUnit w₁ (fun b => s ^ v_sep b), htor₁ _⟩ (true, i, j)
    change (f1 s).val i j = _ at hev
    rw [hev, show (eval (matPt (torUnit w₁ (fun b => s ^ v_sep b))) (f_E (true, i, j))) =
      ∑ a ∈ S1, c1 a * (wtEval a (fun _ => s) : E) from hc1 (fun _ => s)]
    have hwt1 : ∀ a : Weight 1, (wtEval a (fun _ => s) : E) = (s : E) ^ (a 0) := fun a => by
      simp [wtEval, Units.val_zpow_eq_zpow_val]
    simp_rw [hwt1]
    rw [← Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem (fun x : Weight 1 => x 0) ha)]
    exact Finset.sum_congr rfl fun d _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  obtain ⟨b_d, w_m', hbd⟩ := laurent_diag_rep f1 hL_f1
  -- Step 2: Apply `RPar.conjugateT` to conjugate `f1` into `T₂` by some `z ∈ G₂'`.
  have hg_m := SatakeData.group G₂'
  have hi_m := TorBasis.into_irred hM₂.1
  have hc_m := TorBasis.into_closed hM₂.2.1
  have hparam_m : LiuWeyl.WG.torusParam (SatakeData.mats G₂') := by
    rintro t ⟨⟨g, hg, rfl⟩, hdiag⟩
    have hcomm : ∀ s : Fin r₂ → Eˣ, Commute g.val (torUnit w₂ s).val := fun s => by
      change g.val * Matrix.diagonal _ = Matrix.diagonal _ * g.val
      apply Matrix.ext; intro i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst hij; exact mul_comm _ _
      · rw [hdiag i j hij, zero_mul, mul_zero]
    obtain ⟨s, hs⟩ := hmax₂ g hg hcomm
    refine ⟨r₂, s, fun j i => w₂ i j, fun j a => ?_, fun i => ?_⟩
    · refine ⟨torUnit w₂ (Pi.mulSingle j a), htor₂ _, ?_⟩
      apply Matrix.ext; intro u v
      by_cases huv : u = v
      · subst huv
        simp only [torUnit, diagUnit, LiuWeyl.WY.pt, Matrix.diagonal_apply_eq]
        rw [Finset.prod_eq_single j (fun l _ hne => by simp [Pi.mulSingle_eq_of_ne hne])
          (fun h => (h (Finset.mem_univ j)).elim)]
        simp [Pi.mulSingle_eq_same]
      · simp [torUnit, diagUnit, LiuWeyl.WY.pt, Matrix.diagonal_apply_ne _ huv]
    · have h := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i i) hs
      simpa [torUnit, diagUnit, Matrix.diagonal_apply_eq, show ∀ (S : Finset (Fin r₂)) (f : Fin r₂ → Eˣ),
        ((∏ l ∈ S, f l : Eˣ) : E) = ∏ l ∈ S, (f l : E) from fun S f => map_prod (Units.coeHom E) f S] using h
  have hmaxT_m : LiuWeyl.WG.maxT (SatakeData.mats G₂') := by
    rintro _ ⟨g, hg, rfl⟩ hcomm
    have hc : ∀ s : Fin r₂ → Eˣ, Commute g.val (torUnit w₂ s).val := fun s =>
      hcomm (torUnit w₂ s).val ⟨⟨torUnit w₂ s, htor₂ s, rfl⟩,
        fun i j hij => by simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]⟩
    obtain ⟨s, hs⟩ := hmax₂ g hg hc
    exact ⟨⟨g, hg, rfl⟩, fun i j hij => by rw [hs]; simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]⟩
  have had_mem : ∀ s : Eˣ, LiuWeyl.WC.ad b_d.val (LiuWeyl.WY.pt w_m' s) ∈ SatakeData.mats G₂' := fun s => by
    refine ⟨f1 s, (φ _).2, ?_⟩
    have h1 := congrArg (fun x => b_d * x * b_d⁻¹) (hbd s)
    have hL1 : b_d * (b_d⁻¹ * f1 s * b_d) * b_d⁻¹ = f1 s := by
      rw [show b_d * (b_d⁻¹ * f1 s * b_d) * b_d⁻¹ = (b_d * b_d⁻¹) * f1 s * (b_d * b_d⁻¹) by
        simp only [mul_assoc], mul_inv_cancel, one_mul, mul_one]
    rw [hL1] at h1
    have h1' : b_d.val * (diagUnit (fun i => s ^ w_m' i)).val * (b_d⁻¹).val = (f1 s).val :=
      congrArg Units.val h1.symm
    change (f1 s).val = b_d.val * (diagUnit (fun i => s ^ w_m' i)).val * b_d.val⁻¹
    rw [show b_d.val⁻¹ = (b_d⁻¹).val from Matrix.inv_eq_right_inv b_d.val_inv]
    exact h1'.symm
  obtain ⟨zM, hzM_mem, hzM_T⟩ := RPar.conjugateT hg_m hi_m hc_m hparam_m hmaxT_m
    (Matrix.isUnit_iff_isUnit_det _ |>.mp b_d.isUnit) had_mem
  obtain ⟨z, hz_mem, hz_eq⟩ := hzM_mem
  -- Step 3: Deduce `z * φ(T₁) * z⁻¹ = T₂`!
  have hf1_in_T2 : ∀ s : Eˣ, ∃ t₂ : Fin r₂ → Eˣ, z * f1 s * z⁻¹ = torUnit w₂ t₂ := fun s => by
    have hdiag := (hzM_T s).2
    have hmat : (z * f1 s * z⁻¹).val = LiuWeyl.WC.ad (zM * b_d.val) (LiuWeyl.WY.pt w_m' s) := by
      have h1 := congrArg (fun x => b_d * x * b_d⁻¹) (hbd s)
      have hf1_eq : (f1 s).val = b_d.val * (diagUnit (fun i => s ^ w_m' i)).val * (b_d⁻¹).val := by
        have := congrArg Units.val h1; simpa [mul_assoc] using this
      change z.val * (f1 s).val * (z⁻¹).val = (zM * b_d.val) * (diagUnit _).val * (zM * b_d.val)⁻¹
      rw [hf1_eq, hz_eq]
      have hinv : (zM * b_d.val)⁻¹ = (b_d⁻¹).val * (z⁻¹).val :=
        Matrix.inv_eq_right_inv (by
          rw [show zM = z.val from hz_eq.symm]
          change (z.val * b_d.val) * ((b_d⁻¹).val * (z⁻¹).val) = 1
          have := (z * b_d).val_inv; simpa [mul_assoc] using this)
      rw [hinv]; simp [mul_assoc]
    have hcomm : ∀ u : Fin r₂ → Eˣ, Commute (z * f1 s * z⁻¹).val (torUnit w₂ u).val := fun u => by
      change _ * Matrix.diagonal _ = Matrix.diagonal _ * _
      apply Matrix.ext; intro i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst hij; exact mul_comm _ _
      · rw [hmat, hdiag i j hij, zero_mul, mul_zero]
    obtain ⟨t₂, ht₂⟩ := hmax₂ _ (G₂'.mul_mem (G₂'.mul_mem hz_mem (φ _).2) (G₂'.inv_mem hz_mem)) hcomm
    exact ⟨t₂, Units.ext ht₂⟩
  let φ' : G₁E ≃* G₂' := φ.trans (MulAut.conj ⟨z, hz_mem⟩)
  have hT2_in_T1 : ∀ s : Fin r₂ → Eˣ, ∃ t : Fin r₁ → Eˣ, (φ'.symm ⟨torUnit w₂ s, htor₂ s⟩).val = torUnit w₁ t := by
    intro s
    let g₁ : G₁E := φ'.symm ⟨torUnit w₂ s, htor₂ s⟩
    have hcomm_1 : ∀ c : Eˣ, Commute g₁.val.val (diagUnit (fun i => c ^ w_1 i)).val := fun c => by
      obtain ⟨t₂, ht₂⟩ := hf1_in_T2 c
      have hcm : (φ' ⟨torUnit w₁ (fun b => c ^ v_sep b), htor₁ _⟩) * ⟨torUnit w₂ s, htor₂ s⟩ =
          ⟨torUnit w₂ s, htor₂ s⟩ * (φ' ⟨torUnit w₁ (fun b => c ^ v_sep b), htor₁ _⟩) := by
        apply Subtype.ext; apply Units.ext
        change (z * f1 c * z⁻¹).val * (torUnit w₂ s).val = (torUnit w₂ s).val * (z * f1 c * z⁻¹).val
        rw [ht₂]
        change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        exact Matrix.ext fun i j => by by_cases hij : i = j <;> simp [hij, mul_comm]
      have hpull := congrArg φ'.symm hcm
      simp only [map_mul, MulEquiv.symm_apply_apply] at hpull
      have hval := congrArg (fun x : G₁E => x.val.val) hpull
      change (torUnit w₁ (fun b => c ^ v_sep b)).val * g₁.val.val =
        g₁.val.val * (torUnit w₁ (fun b => c ^ v_sep b)).val at hval
      rw [hco_eq c] at hval; exact hval.symm
    have hcomm_all : ∀ t : Fin r₁ → Eˣ, Commute g₁.val.val (torUnit w₁ t).val := fun t => by
      change g₁.val.val * Matrix.diagonal _ = Matrix.diagonal _ * g₁.val.val
      apply Matrix.ext; intro i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst hij; exact mul_comm _ _
      · by_cases hweq : w₁ i = w₁ j
        · simp [hweq, mul_comm]
        · have hne1 : w_1 i ≠ w_1 j := fun h => hweq ((hv_sep i j).mp h)
          let kn : ℕ := (w_1 i - w_1 j).natAbs
          have hk_pos : 0 < kn := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne1)
          have hPne : (Polynomial.X ^ kn - 1 : Polynomial E) ≠ 0 := fun h0 => by
            have := congrArg (fun q : Polynomial E => q.coeff kn) h0
            simp [Polynomial.coeff_X_pow_self, Polynomial.coeff_one, hk_pos.ne'] at this
          have hinf : Set.Infinite {x : E | x ≠ 0} := by
            convert (Set.infinite_univ (α := E)).sdiff (Set.finite_singleton 0) using 1
            ext x; simp
          obtain ⟨x, hx0, hxnot⟩ := hinf.exists_notMem_finset (Polynomial.X ^ kn - 1 : Polynomial E).roots.toFinset
          have hcx : (Units.mk0 x hx0) ^ w_1 i ≠ (Units.mk0 x hx0) ^ w_1 j := fun he => by
            have h1 : (Units.mk0 x hx0) ^ (w_1 i - w_1 j) = 1 := by
              rw [zpow_sub, he, mul_inv_cancel]
            have hxk : x ^ kn = 1 := by
              rcases Int.natAbs_eq (w_1 i - w_1 j) with h2 | h2
              · have h1' : (Units.mk0 x hx0) ^ kn = 1 := by rwa [h2, zpow_natCast] at h1
                simpa using congrArg Units.val h1'
              · have h1' : ((Units.mk0 x hx0) ^ kn)⁻¹ = 1 := by rwa [h2, zpow_neg, zpow_natCast] at h1
                simpa using congrArg Units.val (inv_eq_one.mp h1')
            exact hxnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr
              (by simp [Polynomial.IsRoot.def, hxk])))
          have hc := congrArg (fun M : Matrix (Fin n) (Fin n) E => M i j) (hcomm_1 (Units.mk0 x hx0))
          simp only [diagUnit, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
          have h0 : g₁.val.val i j = 0 := by
            by_contra hg0
            have hveq : (Units.mk0 x hx0 ^ w_1 j : Eˣ).val = (Units.mk0 x hx0 ^ w_1 i : Eˣ).val := by
              simpa [Units.val_zpow_eq_zpow_val] using mul_left_cancel₀ hg0 (by simpa [mul_comm] using hc)
            exact hcx (Units.ext hveq.symm)
          rw [h0, zero_mul, mul_zero]
    obtain ⟨t, ht⟩ := hmax₁ g₁.val g₁.2 hcomm_all
    exact ⟨t, Units.ext ht⟩
  have hT1_in_T2 : ∀ t : Fin r₁ → Eˣ, ∃ s : Fin r₂ → Eˣ, (φ' ⟨torUnit w₁ t, htor₁ t⟩).val = torUnit w₂ s := by
    intro t
    have hcomm : ∀ s : Fin r₂ → Eˣ, Commute (φ' ⟨torUnit w₁ t, htor₁ t⟩).val.val (torUnit w₂ s).val := fun s => by
      obtain ⟨t', ht'⟩ := hT2_in_T1 s
      have hcm : (⟨torUnit w₁ t, htor₁ t⟩ : G₁E) * φ'.symm ⟨torUnit w₂ s, htor₂ s⟩ =
          φ'.symm ⟨torUnit w₂ s, htor₂ s⟩ * ⟨torUnit w₁ t, htor₁ t⟩ := by
        apply Subtype.ext; apply Units.ext
        change (torUnit w₁ t).val * (φ'.symm _).val.val = (φ'.symm _).val.val * (torUnit w₁ t).val
        rw [ht']
        change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        exact Matrix.ext fun i j => by by_cases hij : i = j <;> simp [hij, mul_comm]
      have hpush := congrArg φ' hcm
      simp only [map_mul, MulEquiv.apply_symm_apply] at hpush
      exact congrArg (fun x : G₂' => x.val.val) hpush
    obtain ⟨s, hs⟩ := hmax₂ _ (φ' ⟨torUnit w₁ t, htor₁ t⟩).2 hcomm
    exact ⟨s, Units.ext hs⟩
  -- Step 4: Extract `τ : (Fin r₂ → Eˣ) ≃* (Fin r₁ → Eˣ)` and its character matrices `M, N`.
  have hspan₁ : ∀ a : Fin r₁ → ℤ, ∃ e : Fin n → ℤ, ∀ b, a b = ∑ i, e i * w₁ i b := hM₁.2.2.2.1
  have hspan₂ : ∀ a : Fin r₂ → ℤ, ∃ e : Fin m → ℤ, ∀ b, a b = ∑ i, e i * w₂ i b := hM₂.2.2.2.1
  have htor_inj : ∀ {q r : ℕ} (w : Fin q → Fin r → ℤ),
      (∀ a : Fin r → ℤ, ∃ e : Fin q → ℤ, ∀ b, a b = ∑ i, e i * w i b) →
      Function.Injective (fun t : Fin r → Eˣ => torUnit w t) := fun {q r} w hw t₁ t₂ h => by
    funext b
    obtain ⟨e, he⟩ := hw (Pi.single b 1)
    have hprod : ∀ i : Fin q, ∏ l, t₁ l ^ w i l = ∏ l, t₂ l ^ w i l := fun i => by
      have h1 := congrArg (fun M : (Matrix (Fin q) (Fin q) E)ˣ => M.val i i) h
      exact Units.ext (by simpa [torUnit, diagUnit, Matrix.diagonal_apply_eq] using h1)
    have hp_eq : ∀ t : Fin r → Eˣ, ∏ i : Fin q, (∏ l : Fin r, t l ^ w i l) ^ e i = t b := fun t => by
      have hprod_zpow : ∀ {ι : Type} (u : Finset ι) (f : ι → Eˣ) (z : ℤ),
          (∏ l ∈ u, f l) ^ z = ∏ l ∈ u, f l ^ z := fun u f z => by
        induction u using Finset.induction_on with
        | empty => simp
        | insert l u hl ih => rw [Finset.prod_insert hl, mul_zpow, ih, Finset.prod_insert hl]
      have hp : ∀ {ι : Type} (u : Finset ι) (c : Eˣ) (g : ι → ℤ), ∏ l ∈ u, c ^ g l = c ^ ∑ l ∈ u, g l :=
        fun u c g => by induction u using Finset.induction_on with
        | empty => simp
        | insert l u hl ih => rw [Finset.prod_insert hl, Finset.sum_insert hl, zpow_add, ih]
      calc ∏ i : Fin q, (∏ l : Fin r, t l ^ w i l) ^ e i
          = ∏ i : Fin q, ∏ l : Fin r, t l ^ (w i l * e i) :=
            Finset.prod_congr rfl fun i _ => by
              rw [hprod_zpow]; exact Finset.prod_congr rfl fun l _ => (zpow_mul _ _ _).symm
        _ = ∏ l : Fin r, ∏ i : Fin q, t l ^ (e i * w i l) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun i _ => by rw [mul_comm]
        _ = ∏ l : Fin r, t l ^ (∑ i : Fin q, e i * w i l) := Finset.prod_congr rfl fun l _ => hp _ _ _
        _ = ∏ l : Fin r, t l ^ (if l = b then (1 : ℤ) else 0) := Finset.prod_congr rfl fun l _ => by
            have h : ∑ i : Fin q, e i * w i l = if l = b then 1 else 0 := by
              simpa [Pi.single_apply] using (he l).symm
            rw [h]
        _ = t b := by
            rw [Finset.prod_eq_single b (fun l _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ b)).elim)]
            simp
    rw [← hp_eq t₁, ← hp_eq t₂]
    exact Finset.prod_congr rfl fun i _ => by rw [hprod i]
  have htor_mul : ∀ {q r : ℕ} (w : Fin q → Fin r → ℤ) (t₁ t₂ : Fin r → Eˣ),
      torUnit w (t₁ * t₂) = torUnit w t₁ * torUnit w t₂ := fun w t₁ t₂ =>
    Units.ext (Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp only [torUnit, diagUnit, Units.val_mul,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
        rw [← Units.val_mul]; congr 1
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l _ => mul_zpow (t₁ l) (t₂ l) (w i l)
      · simp [torUnit, diagUnit, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij])
  have htor_inv : ∀ {q r : ℕ} (w : Fin q → Fin r → ℤ) (t : Fin r → Eˣ),
      (torUnit w t).inv = (torUnit w (fun l => (t l)⁻¹)).val := fun w t => by
    have h1 : (torUnit w t)⁻¹ = torUnit w (fun l => (t l)⁻¹) :=
      (eq_inv_of_mul_eq_one_right (Units.ext (Matrix.ext fun a b => by
        by_cases hab : a = b
        · subst hab
          rw [Units.val_mul, show (torUnit w t).val * (torUnit w fun l => (t l)⁻¹).val =
            Matrix.diagonal (fun i => (∏ l, t l ^ w i l : Eˣ).val * (∏ l, (t l)⁻¹ ^ w i l : Eˣ).val) from
            Matrix.diagonal_mul_diagonal _ _, Matrix.diagonal_apply_eq, ← Units.val_mul,
            ← Finset.prod_mul_distrib, Finset.prod_eq_one fun l _ => by rw [← mul_zpow, mul_inv_cancel, one_zpow],
            Units.val_one]
          simp
        · simp [torUnit, diagUnit, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]))).symm
    exact congrArg Units.val h1
  choose τf hτf using hT2_in_T1
  choose τg hτg using hT1_in_T2
  have hfg : ∀ s, τg (τf s) = s := fun s => htor_inj w₂ hspan₂ (by
    dsimp only; rw [← hτg (τf s)]
    have heq : (⟨torUnit w₁ (τf s), htor₁ _⟩ : G₁E) = φ'.symm ⟨torUnit w₂ s, htor₂ s⟩ :=
      Subtype.ext (hτf s).symm
    rw [heq, MulEquiv.apply_symm_apply])
  have hgf : ∀ t, τf (τg t) = t := fun t => htor_inj w₁ hspan₁ (by
    dsimp only; rw [← hτf (τg t)]
    have heq : (⟨torUnit w₂ (τg t), htor₂ _⟩ : G₂') = φ' ⟨torUnit w₁ t, htor₁ t⟩ :=
      Subtype.ext (hτg t).symm
    rw [heq, MulEquiv.symm_apply_apply])
  have hτf_mul : ∀ s₁ s₂, τf (s₁ * s₂) = τf s₁ * τf s₂ := fun s₁ s₂ => htor_inj w₁ hspan₁ (by
    dsimp only; have h1 := hτf (s₁ * s₂); have h2 := hτf s₁; have h3 := hτf s₂
    rw [htor_mul, ← h2, ← h3, ← h1]
    have heq : (⟨torUnit w₂ (s₁ * s₂), htor₂ _⟩ : G₂') =
        ⟨torUnit w₂ s₁, htor₂ s₁⟩ * ⟨torUnit w₂ s₂, htor₂ s₂⟩ := Subtype.ext (htor_mul w₂ s₁ s₂)
    rw [heq, map_mul]; rfl)
  have hτg_mul : ∀ t₁ t₂, τg (t₁ * t₂) = τg t₁ * τg t₂ := fun t₁ t₂ => htor_inj w₂ hspan₂ (by
    dsimp only; have h1 := hτg (t₁ * t₂); have h2 := hτg t₁; have h3 := hτg t₂
    rw [htor_mul, ← h2, ← h3, ← h1]
    have heq : (⟨torUnit w₁ (t₁ * t₂), htor₁ _⟩ : G₁E) =
        ⟨torUnit w₁ t₁, htor₁ t₁⟩ * ⟨torUnit w₁ t₂, htor₁ t₂⟩ := Subtype.ext (htor_mul w₁ t₁ t₂)
    rw [heq, map_mul]; rfl)
  have hτf_one : τf 1 = 1 := htor_inj w₁ hspan₁ (by
    dsimp only; rw [← hτf 1]
    have heq : (⟨torUnit w₂ 1, htor₂ 1⟩ : G₂') = 1 := Subtype.ext (Units.ext (Matrix.ext fun i j => by
      by_cases hij : i = j <;> simp [torUnit, diagUnit, hij]))
    rw [heq, map_one]
    exact (Units.ext (Matrix.ext fun i j => by by_cases hij : i = j <;> simp [torUnit, diagUnit, hij])).symm)
  have hτg_one : τg 1 = 1 := by rw [← hτf_one, hfg]
  have htor_laurent : ∀ {q r : ℕ} (w : Fin q → Fin r → ℤ) (k : Bool × Fin q × Fin q),
      LaurentCoord (fun t : Fin r → Eˣ => matPt (torUnit w t) k) := by
    rintro q r w ⟨bl, i, j⟩
    by_cases hij : i = j
    · subst hij
      cases bl
      · refine ⟨{-w i}, fun _ => 1, fun t => ?_⟩
        simp only [matPt, Bool.false_eq_true, ite_false, htor_inv w t, torUnit, diagUnit,
          Matrix.diagonal_apply_eq, Finset.sum_singleton, one_mul, wtEval, Pi.neg_apply]
        congr 1; rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun l _ => by rw [← zpow_neg_one, ← zpow_mul, mul_neg_one]
      · refine ⟨{w i}, fun _ => 1, fun t => by simp [matPt, torUnit, diagUnit, wtEval]⟩
    · refine ⟨∅, fun _ => 0, fun t => ?_⟩
      cases bl
      · simp [matPt, htor_inv w t, torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]
      · simp [matPt, torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]
  have hcoord_prod : ∀ {q r : ℕ} (w : Fin q → Fin r → ℤ)
      (hw : ∀ a : Fin r → ℤ, ∃ e : Fin q → ℤ, ∀ b, a b = ∑ i, e i * w i b) (b : Fin r),
      LaurentCoord (fun t : Fin r → Eˣ => (t b : E)) := fun w hw b =>
    ⟨{Pi.single b 1}, fun _ => 1, fun t => by simp [wtEval, Pi.single_apply]⟩
  have hτf_L : ∀ b : Fin r₁, LaurentCoord (fun s => (τf s b : E)) := fun b => by
    obtain ⟨e, he⟩ := hspan₁ (Pi.single b 1)
    have hinv_e : ∀ i : Fin n, LaurentCoord (fun s => (torUnit w₁ (τf s)).val i i) ∧
        LaurentCoord (fun s => (torUnit w₁ (τf s)).inv i i) := fun i => by
      have hz_inv : ∀ k : Bool × Fin m × Fin m,
          LaurentCoord (fun s => matPt (((⟨z⁻¹, G₂'.inv_mem hz_mem⟩ : G₂') * ⟨torUnit w₂ s, htor₂ s⟩ * ⟨z, hz_mem⟩) : G₂').val k) := fun k => by
        have hlin : ∀ (l : Bool × Fin m × Fin m),
            ∃ p : MvPolynomial (Bool × Fin m × Fin m) E,
              ∀ y : (Matrix (Fin m) (Fin m) E)ˣ,
                matPt (z⁻¹ * y * z) l = eval (matPt y) p := by
          rintro ⟨bl, u, v⟩
          cases bl
          · refine ⟨∑ a : Fin m, ∑ c : Fin m, C (z⁻¹.val u a * z.val c v) * X (false, a, c), fun y => ?_⟩
            have hinv_c : (z⁻¹ * y * z).inv = z⁻¹.val * y.inv * z.val :=
              congrArg Units.val (show (z⁻¹ * y * z)⁻¹ = z⁻¹ * y⁻¹ * z by simp [mul_inv_rev, mul_assoc])
            simp only [matPt, Bool.false_eq_true, ite_false, hinv_c, map_sum, map_mul, eval_C, eval_X,
              Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
          · refine ⟨∑ a : Fin m, ∑ c : Fin m, C (z⁻¹.val u a * z.val c v) * X (true, a, c), fun y => ?_⟩
            change (z⁻¹.val * y.val * z.val) u v = _
            simp only [map_sum, map_mul, eval_C, eval_X, matPt, ite_true,
              Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
        obtain ⟨p, hp⟩ := hlin k
        have heq : (fun s => matPt (((⟨z⁻¹, G₂'.inv_mem hz_mem⟩ : G₂') * ⟨torUnit w₂ s, htor₂ s⟩ * ⟨z, hz_mem⟩) : G₂').val k) =
            fun s => eval (matPt (torUnit w₂ s)) p := funext fun s => hp (torUnit w₂ s)
        rw [heq]; exact laurentCoord_eval _ (htor_laurent w₂) p
      have hpos := laurentCoord_eval _ hz_inv (h_E (true, i, i))
      have hneg := laurentCoord_eval _ hz_inv (h_E (false, i, i))
      have hL1 : (fun s => (torUnit w₁ (τf s)).val i i) =
          fun s => eval (matPt (((⟨z⁻¹, G₂'.inv_mem hz_mem⟩ : G₂') * ⟨torUnit w₂ s, htor₂ s⟩ * ⟨z, hz_mem⟩) : G₂').val) (h_E (true, i, i)) := by
        funext s; rw [← hτf s]; exact hh_eq _ (true, i, i)
      have hL2 : (fun s => (torUnit w₁ (τf s)).inv i i) =
          fun s => eval (matPt (((⟨z⁻¹, G₂'.inv_mem hz_mem⟩ : G₂') * ⟨torUnit w₂ s, htor₂ s⟩ * ⟨z, hz_mem⟩) : G₂').val) (h_E (false, i, i)) := by
        funext s; rw [← hτf s]; exact hh_eq _ (false, i, i)
      exact ⟨hL1 ▸ hpos, hL2 ▸ hneg⟩
    let q : MvPolynomial (Bool × Fin n × Fin n) E :=
      ∏ i : Fin n, if 0 ≤ e i then (X (true, i, i)) ^ (e i).toNat else (X (false, i, i)) ^ (-e i).toNat
    have heq_b : (fun s => (τf s b : E)) =
        fun s => eval (fun k => if k.1 then (torUnit w₁ (τf s)).val k.2.1 k.2.2
          else (torUnit w₁ (τf s)).inv k.2.1 k.2.2) q := by
      funext s
      have hinv_t : ∀ i : Fin n, (torUnit w₁ (τf s)).inv i i = ((∏ l, τf s l ^ w₁ i l : Eˣ)⁻¹ : Eˣ).val := fun i => by
        rw [htor_inv w₁ (τf s)]; simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
        congr 1; rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun l _ => inv_zpow _ _
      have hp_eq : ∏ i : Fin n, (∏ l : Fin r₁, τf s l ^ w₁ i l) ^ e i = τf s b := by
        have hprod_zpow : ∀ {ι : Type} (u : Finset ι) (f : ι → Eˣ) (z : ℤ),
            (∏ l ∈ u, f l) ^ z = ∏ l ∈ u, f l ^ z := fun u f z => by
          induction u using Finset.induction_on with
          | empty => simp
          | insert l u hl ih => rw [Finset.prod_insert hl, mul_zpow, ih, Finset.prod_insert hl]
        have hp : ∀ {ι : Type} (u : Finset ι) (c : Eˣ) (g : ι → ℤ), ∏ l ∈ u, c ^ g l = c ^ ∑ l ∈ u, g l :=
          fun u c g => by induction u using Finset.induction_on with
          | empty => simp
          | insert l u hl ih => rw [Finset.prod_insert hl, Finset.sum_insert hl, zpow_add, ih]
        calc ∏ i : Fin n, (∏ l : Fin r₁, τf s l ^ w₁ i l) ^ e i
            = ∏ i : Fin n, ∏ l : Fin r₁, τf s l ^ (w₁ i l * e i) :=
              Finset.prod_congr rfl fun i _ => by
                rw [hprod_zpow]; exact Finset.prod_congr rfl fun l _ => (zpow_mul _ _ _).symm
          _ = ∏ l : Fin r₁, ∏ i : Fin n, τf s l ^ (e i * w₁ i l) := by
              rw [Finset.prod_comm]
              exact Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun i _ => by rw [mul_comm]
          _ = ∏ l : Fin r₁, τf s l ^ (∑ i : Fin n, e i * w₁ i l) := Finset.prod_congr rfl fun l _ => hp _ _ _
          _ = ∏ l : Fin r₁, τf s l ^ (if l = b then (1 : ℤ) else 0) := Finset.prod_congr rfl fun l _ => by
              have h : ∑ i : Fin n, e i * w₁ i l = if l = b then 1 else 0 := by
                simpa [Pi.single_apply] using (he l).symm
              rw [h]
          _ = τf s b := by
              rw [Finset.prod_eq_single b (fun l _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ b)).elim)]
              simp
      rw [← hp_eq]; dsimp only [q]; rw [map_prod]
      rw [show ((∏ i : Fin n, (∏ l : Fin r₁, τf s l ^ w₁ i l) ^ e i : Eˣ) : E) =
        ∏ i : Fin n, (((∏ l : Fin r₁, τf s l ^ w₁ i l) ^ e i : Eˣ) : E) from
        map_prod (Units.coeHom E) _ _]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : 0 ≤ e i
      · rw [ite_eq_left hi, map_pow, eval_X,
          show (if (true, i, i).1 then (torUnit w₁ (τf s)).val (true, i, i).2.1 (true, i, i).2.2
            else (torUnit w₁ (τf s)).inv (true, i, i).2.1 (true, i, i).2.2) =
            ((∏ l, τf s l ^ w₁ i l : Eˣ) : E) by simp [torUnit, diagUnit]]
        conv_lhs => rw [show e i = ((e i).toNat : ℤ) by omega]
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
      · rw [ite_eq_right hi, map_pow, eval_X,
          show (if (false, i, i).1 then (torUnit w₁ (τf s)).val (false, i, i).2.1 (false, i, i).2.2
            else (torUnit w₁ (τf s)).inv (false, i, i).2.1 (false, i, i).2.2) =
            (((∏ l, τf s l ^ w₁ i l : Eˣ)⁻¹ : Eˣ) : E) by simpa using hinv_t i]
        conv_lhs => rw [show e i = -((-e i).toNat : ℤ) by omega]
        rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val, inv_pow]
    rw [heq_b]
    refine laurentCoord_eval _ (fun k => ?_) q
    rcases k with ⟨bl, u, v⟩
    by_cases huv : u = v
    · subst huv; cases bl
      · exact (hinv_e u).2
      · exact (hinv_e u).1
    · refine ⟨∅, fun _ => 0, fun s => ?_⟩
      cases bl
      · simp [htor_inv w₁ (τf s), torUnit, diagUnit, Matrix.diagonal_apply_ne _ huv]
      · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ huv]
  have hτg_L : ∀ a : Fin r₂, LaurentCoord (fun t => (τg t a : E)) := fun a => by
    obtain ⟨e, he⟩ := hspan₂ (Pi.single a 1)
    have hinv_e : ∀ i : Fin m, LaurentCoord (fun t => (torUnit w₂ (τg t)).val i i) ∧
        LaurentCoord (fun t => (torUnit w₂ (τg t)).inv i i) := fun i => by
      have hz_inv : ∀ k : Bool × Fin m × Fin m,
          LaurentCoord (fun t => matPt (z * (φ ⟨torUnit w₁ t, htor₁ t⟩).val * z⁻¹) k) := fun k => by
        have hlin : ∀ (l : Bool × Fin m × Fin m),
            ∃ p : MvPolynomial (Bool × Fin m × Fin m) E,
              ∀ y : (Matrix (Fin m) (Fin m) E)ˣ, matPt (z * y * z⁻¹) l = eval (matPt y) p := by
          rintro ⟨bl, u, v⟩; cases bl
          · refine ⟨∑ c : Fin m, ∑ d : Fin m, C (z.val u c * z⁻¹.val d v) * X (false, c, d), fun y => ?_⟩
            have hinv_c : (z * y * z⁻¹).inv = z.val * y.inv * z⁻¹.val :=
              congrArg Units.val (show (z * y * z⁻¹)⁻¹ = z * y⁻¹ * z⁻¹ by simp [mul_inv_rev, mul_assoc])
            simp only [matPt, Bool.false_eq_true, ite_false, hinv_c, map_sum, map_mul, eval_C, eval_X,
              Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
          · refine ⟨∑ c : Fin m, ∑ d : Fin m, C (z.val u c * z⁻¹.val d v) * X (true, c, d), fun y => ?_⟩
            change (z.val * y.val * z⁻¹.val) u v = _
            simp only [map_sum, map_mul, eval_C, eval_X, matPt, ite_true,
              Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        obtain ⟨p, hp⟩ := hlin k
        have heq : (fun t => matPt (z * (φ ⟨torUnit w₁ t, htor₁ t⟩).val * z⁻¹) k) =
            fun t => eval (fun l => eval (matPt (torUnit w₁ t)) (f_E l)) p :=
          funext fun t => (hp _).trans (congrArg (fun f => eval f p) (funext fun l => hf_eq _ l))
        rw [heq]; exact laurentCoord_eval _ (fun l => laurentCoord_eval _ (htor_laurent w₁) (f_E l)) p
      have h1 : (fun t => (torUnit w₂ (τg t)).val i i) =
          fun t => matPt (z * (φ ⟨torUnit w₁ t, htor₁ t⟩).val * z⁻¹) (true, i, i) :=
        funext fun t => by rw [← hτg t]; rfl
      have h2 : (fun t => (torUnit w₂ (τg t)).inv i i) =
          fun t => matPt (z * (φ ⟨torUnit w₁ t, htor₁ t⟩).val * z⁻¹) (false, i, i) :=
        funext fun t => by rw [← hτg t]; rfl
      exact ⟨h1 ▸ hz_inv (true, i, i), h2 ▸ hz_inv (false, i, i)⟩
    let q : MvPolynomial (Bool × Fin m × Fin m) E :=
      ∏ i : Fin m, if 0 ≤ e i then (X (true, i, i)) ^ (e i).toNat else (X (false, i, i)) ^ (-e i).toNat
    have heq_a : (fun t => (τg t a : E)) =
        fun t => eval (fun k => if k.1 then (torUnit w₂ (τg t)).val k.2.1 k.2.2
          else (torUnit w₂ (τg t)).inv k.2.1 k.2.2) q := by
      funext t
      have hinv_t : ∀ i : Fin m, (torUnit w₂ (τg t)).inv i i = ((∏ l, τg t l ^ w₂ i l : Eˣ)⁻¹ : Eˣ).val := fun i => by
        rw [htor_inv w₂ (τg t)]; simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]
        congr 1; rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun l _ => inv_zpow _ _
      have hp_eq : ∏ i : Fin m, (∏ l : Fin r₂, τg t l ^ w₂ i l) ^ e i = τg t a := by
        have hprod_zpow : ∀ {ι : Type} (u : Finset ι) (f : ι → Eˣ) (z : ℤ),
            (∏ l ∈ u, f l) ^ z = ∏ l ∈ u, f l ^ z := fun u f z => by
          induction u using Finset.induction_on with
          | empty => simp
          | insert l u hl ih => rw [Finset.prod_insert hl, mul_zpow, ih, Finset.prod_insert hl]
        have hp : ∀ {ι : Type} (u : Finset ι) (c : Eˣ) (g : ι → ℤ), ∏ l ∈ u, c ^ g l = c ^ ∑ l ∈ u, g l :=
          fun u c g => by induction u using Finset.induction_on with
          | empty => simp
          | insert l u hl ih => rw [Finset.prod_insert hl, Finset.sum_insert hl, zpow_add, ih]
        calc ∏ i : Fin m, (∏ l : Fin r₂, τg t l ^ w₂ i l) ^ e i
            = ∏ i : Fin m, ∏ l : Fin r₂, τg t l ^ (w₂ i l * e i) :=
              Finset.prod_congr rfl fun i _ => by
                rw [hprod_zpow]; exact Finset.prod_congr rfl fun l _ => (zpow_mul _ _ _).symm
          _ = ∏ l : Fin r₂, ∏ i : Fin m, τg t l ^ (e i * w₂ i l) := by
              rw [Finset.prod_comm]
              exact Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun i _ => by rw [mul_comm]
          _ = ∏ l : Fin r₂, τg t l ^ (∑ i : Fin m, e i * w₂ i l) := Finset.prod_congr rfl fun l _ => hp _ _ _
          _ = ∏ l : Fin r₂, τg t l ^ (if l = a then (1 : ℤ) else 0) := Finset.prod_congr rfl fun l _ => by
              have h : ∑ i : Fin m, e i * w₂ i l = if l = a then 1 else 0 := by
                simpa [Pi.single_apply] using (he l).symm
              rw [h]
          _ = τg t a := by
              rw [Finset.prod_eq_single a (fun l _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ a)).elim)]
              simp
      rw [← hp_eq]; dsimp only [q]; rw [map_prod]
      rw [show ((∏ i : Fin m, (∏ l : Fin r₂, τg t l ^ w₂ i l) ^ e i : Eˣ) : E) =
        ∏ i : Fin m, (((∏ l : Fin r₂, τg t l ^ w₂ i l) ^ e i : Eˣ) : E) from
        map_prod (Units.coeHom E) _ _]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : 0 ≤ e i
      · rw [ite_eq_left hi, map_pow, eval_X,
          show (if (true, i, i).1 then (torUnit w₂ (τg t)).val (true, i, i).2.1 (true, i, i).2.2
            else (torUnit w₂ (τg t)).inv (true, i, i).2.1 (true, i, i).2.2) =
            ((∏ l, τg t l ^ w₂ i l : Eˣ) : E) by simp [torUnit, diagUnit]]
        conv_lhs => rw [show e i = ((e i).toNat : ℤ) by omega]
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
      · rw [ite_eq_right hi, map_pow, eval_X,
          show (if (false, i, i).1 then (torUnit w₂ (τg t)).val (false, i, i).2.1 (false, i, i).2.2
            else (torUnit w₂ (τg t)).inv (false, i, i).2.1 (false, i, i).2.2) =
            (((∏ l, τg t l ^ w₂ i l : Eˣ)⁻¹ : Eˣ) : E) by simpa using hinv_t i]
        conv_lhs => rw [show e i = -((-e i).toNat : ℤ) by omega]
        rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val, inv_pow]
    rw [heq_a]
    refine laurentCoord_eval _ (fun k => ?_) q
    rcases k with ⟨bl, u, v⟩
    by_cases huv : u = v
    · subst huv; cases bl
      · exact (hinv_e u).2
      · exact (hinv_e u).1
    · refine ⟨∅, fun _ => 0, fun t => ?_⟩
      cases bl
      · simp [htor_inv w₂ (τg t), torUnit, diagUnit, Matrix.diagonal_apply_ne _ huv]
      · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ huv]
  have hM_row : ∀ b : Fin r₁, ∃ rM : Fin r₂ → ℤ, ∀ s, τf s b = ∏ a, s a ^ rM a := fun b => by
    let χ : SplitPoints r₂ E →* E :=
      { toFun := fun s => (τf s b : E)
        map_one' := by simp [hτf_one]
        map_mul' := fun s₁ s₂ => by simp [hτf_mul] }
    obtain ⟨rM, hrM⟩ := FL.hom_character χ (hτf_L b)
    exact ⟨rM, fun s => Units.ext (hrM s)⟩
  have hN_row : ∀ a : Fin r₂, ∃ rN : Fin r₁ → ℤ, ∀ t, τg t a = ∏ b, t b ^ rN b := fun a => by
    let χ : SplitPoints r₁ E →* E :=
      { toFun := fun t => (τg t a : E)
        map_one' := by simp [hτg_one]
        map_mul' := fun t₁ t₂ => by simp [hτg_mul] }
    obtain ⟨rN, hrN⟩ := FL.hom_character χ (hτg_L a)
    exact ⟨rN, fun t => Units.ext (hrN t)⟩
  choose M hM using hM_row
  choose N hN using hN_row
  let MM : Matrix (Fin r₁) (Fin r₂) ℤ := Matrix.of M
  let NN : Matrix (Fin r₂) (Fin r₁) ℤ := Matrix.of N
  have hp_zpow : ∀ {ι : Type} (u : Finset ι) (c : Eˣ) (g : ι → ℤ), ∏ l ∈ u, c ^ g l = c ^ ∑ l ∈ u, g l :=
    fun u c g => by induction u using Finset.induction_on with
    | empty => simp
    | insert l u hl ih => rw [Finset.prod_insert hl, Finset.sum_insert hl, zpow_add, ih]
  have hprod_zpow_E : ∀ {ι : Type} (u : Finset ι) (f : ι → Eˣ) (z : ℤ),
      (∏ l ∈ u, f l) ^ z = ∏ l ∈ u, f l ^ z := fun u f z => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert l u hl ih => rw [Finset.prod_insert hl, mul_zpow, ih, Finset.prod_insert hl]
  have hMN : MM * NN = 1 := by
    apply Matrix.ext; intro b c
    have hch := PI.CQ.character_unique (K := E) (a := fun d => (MM * NN) b d) (b := Pi.single b 1)
    have hbc := congrFun (hch (fun t => by
      have h1 : τf (τg t) b = t b := congrFun (hgf t) b
      have h2 : τf (τg t) b = ∏ d : Fin r₁, t d ^ (MM * NN) b d := by
        rw [hM b (τg t)]
        calc ∏ a : Fin r₂, (τg t a) ^ M b a
            = ∏ a : Fin r₂, ∏ d : Fin r₁, t d ^ (N a d * M b a) :=
              Finset.prod_congr rfl fun a _ => by
                rw [hN a t, hprod_zpow_E]
                exact Finset.prod_congr rfl fun d _ => (zpow_mul _ _ _).symm
          _ = ∏ d : Fin r₁, ∏ a : Fin r₂, t d ^ (M b a * N a d) := by
              rw [Finset.prod_comm]
              exact Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun a _ => by rw [mul_comm]
          _ = ∏ d : Fin r₁, t d ^ (∑ a : Fin r₂, M b a * N a d) :=
              Finset.prod_congr rfl fun d _ => hp_zpow _ _ _
      exact congrArg Units.val (h2.symm.trans (h1.trans (by
        let sb : Fin r₁ → ℤ := Pi.single b 1
        change t b = ∏ d : Fin r₁, t d ^ sb d
        rw [Finset.prod_eq_single b (fun d _ hne => by simp [sb, Pi.single_eq_of_ne hne]) (fun h => (h (Finset.mem_univ b)).elim)]
        simp [sb, Pi.single_eq_same]))))) c
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hbc
  have hNM : NN * MM = 1 := by
    apply Matrix.ext; intro a c
    have hch := PI.CQ.character_unique (K := E) (a := fun d => (NN * MM) a d) (b := Pi.single a 1)
    have hac := congrFun (hch (fun s => by
      have h1 : τg (τf s) a = s a := congrFun (hfg s) a
      have h2 : τg (τf s) a = ∏ d : Fin r₂, s d ^ (NN * MM) a d := by
        rw [hN a (τf s)]
        calc ∏ b : Fin r₁, (τf s b) ^ N a b
            = ∏ b : Fin r₁, ∏ d : Fin r₂, s d ^ (M b d * N a b) :=
              Finset.prod_congr rfl fun b _ => by
                rw [hM b s, hprod_zpow_E]
                exact Finset.prod_congr rfl fun d _ => (zpow_mul _ _ _).symm
          _ = ∏ d : Fin r₂, ∏ b : Fin r₁, s d ^ (N a b * M b d) := by
              rw [Finset.prod_comm]
              exact Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun b _ => by rw [mul_comm]
          _ = ∏ d : Fin r₂, s d ^ (∑ b : Fin r₁, N a b * M b d) :=
              Finset.prod_congr rfl fun d _ => hp_zpow _ _ _
      exact congrArg Units.val (h2.symm.trans (h1.trans (by
        let sa : Fin r₂ → ℤ := Pi.single a 1
        change s a = ∏ d : Fin r₂, s d ^ sa d
        rw [Finset.prod_eq_single a (fun d _ hne => by simp [sa, Pi.single_eq_of_ne hne]) (fun h => (h (Finset.mem_univ a)).elim)]
        simp [sa, Pi.single_eq_same]))))) c
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hac
  have hr : r₁ = r₂ := by
    let eQ : (Fin r₂ → ℚ) ≃ₗ[ℚ] (Fin r₁ → ℚ) :=
      { toLinearMap := Matrix.toLin' (MM.map (Int.castRingHom ℚ))
        invFun := Matrix.toLin' (NN.map (Int.castRingHom ℚ))
        left_inv := fun v => by
          change (Matrix.toLin' (NN.map (Int.castRingHom ℚ))).comp (Matrix.toLin' (MM.map (Int.castRingHom ℚ))) v = v
          rw [← Matrix.toLin'_mul, show NN.map (Int.castRingHom ℚ) * MM.map (Int.castRingHom ℚ) =
            (NN * MM).map (Int.castRingHom ℚ) from Matrix.ext fun i j => by simp [Matrix.mul_apply, map_sum, map_mul], hNM]
          simp
        right_inv := fun v => by
          change (Matrix.toLin' (MM.map (Int.castRingHom ℚ))).comp (Matrix.toLin' (NN.map (Int.castRingHom ℚ))) v = v
          rw [← Matrix.toLin'_mul, show MM.map (Int.castRingHom ℚ) * NN.map (Int.castRingHom ℚ) =
            (MM * NN).map (Int.castRingHom ℚ) from Matrix.ext fun i j => by simp [Matrix.mul_apply, map_sum, map_mul], hMN]
          simp }
    have := eQ.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    exact this.symm
  refine ⟨z, hz_mem, hr, MM, NN, hMN, hNM, fun s => ?_⟩
  have htw : torUnit (fun i a => ∑ b : Fin r₁, w₁ i b * MM b a) s = torUnit w₁ (τf s) := by
    apply Units.ext; apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]; congr 1
      calc ∏ a : Fin r₂, s a ^ (∑ b : Fin r₁, w₁ i b * M b a)
          = ∏ a : Fin r₂, ∏ b : Fin r₁, s a ^ (M b a * w₁ i b) :=
            Finset.prod_congr rfl fun a _ => by
              rw [← hp_zpow]; exact Finset.prod_congr rfl fun b _ => by rw [mul_comm]
        _ = ∏ b : Fin r₁, (∏ a : Fin r₂, s a ^ M b a) ^ w₁ i b := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun b _ => ?_
            rw [hprod_zpow_E]; exact Finset.prod_congr rfl fun a _ => zpow_mul _ _ _
        _ = ∏ b : Fin r₁, τf s b ^ w₁ i b := Finset.prod_congr rfl fun b _ => by rw [← hM b s]
    · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]
  exact ⟨⟨torUnit w₁ (τf s), htor₁ _⟩, htw.symm, by
    change (φ' ⟨torUnit w₁ (τf s), htor₁ _⟩).val = torUnit w₂ s
    have h1 : (⟨torUnit w₁ (τf s), htor₁ _⟩ : G₁E) = φ'.symm ⟨torUnit w₂ s, htor₂ s⟩ :=
      Subtype.ext (hτf s).symm
    rw [h1, MulEquiv.apply_symm_apply]⟩

/-- Reindex a split reductive model `(G₁, w₁, R₀)` by `M, N ∈ GL(r, ℤ)` (`M * N = 1`, `N * M = 1`). -/
theorem model_reindex
    {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    (G₁ : Subgroup (Matrix (Fin n) (Fin n) K)ˣ)
    (w₁ : Fin n → Fin r → ℤ) (R₀ : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hM₁ : SatakeData.model G₁ w₁ R₀)
    (M N : Matrix (Fin r) (Fin r) ℤ) (hMN : M * N = 1) (hNM : N * M = 1) :
    let w₁' : Fin n → Fin r → ℤ := fun i a => ∑ b : Fin r, w₁ i b * M b a
    let R₀' : Finset ((Fin r → ℤ) × (Fin r → ℤ)) :=
      R₀.image fun p => (fun a => ∑ b : Fin r, M b a * p.1 b, fun a => ∑ b : Fin r, N a b * p.2 b)
    RootS.Data R₀' ∧ PinBundle.Model G₁ w₁' R₀' := by
  classical
  intro w₁' R₀'
  have hp_zpow : ∀ {ι : Type} (u : Finset ι) (c : Kˣ) (g : ι → ℤ), ∏ l ∈ u, c ^ g l = c ^ ∑ l ∈ u, g l :=
    fun u c g => by induction u using Finset.induction_on with
    | empty => simp
    | insert l u hl ih => rw [Finset.prod_insert hl, Finset.sum_insert hl, zpow_add, ih]
  have hprod_zpow : ∀ {ι : Type} (u : Finset ι) (f : ι → Kˣ) (z : ℤ),
      (∏ a ∈ u, f a) ^ z = ∏ a ∈ u, f a ^ z := fun u f z => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => rw [Finset.prod_insert ha, mul_zpow, ih, Finset.prod_insert ha]
  let τ : (Fin r → Kˣ) → (Fin r → Kˣ) := fun s b => ∏ a : Fin r, s a ^ M b a
  let σ : (Fin r → Kˣ) → (Fin r → Kˣ) := fun t a => ∏ b : Fin r, t b ^ N a b
  have hτσ : ∀ t, τ (σ t) = t := fun t => funext fun b => by
    calc ∏ a, (∏ c, t c ^ N a c) ^ M b a
        = ∏ c, ∏ a, t c ^ (M b a * N a c) := by
          trans ∏ a, ∏ c, t c ^ (N a c * M b a)
          · exact Finset.prod_congr rfl fun a _ => by
              rw [hprod_zpow]; exact Finset.prod_congr rfl fun c _ => (zpow_mul _ _ _).symm
          · rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun a _ => by rw [mul_comm]
      _ = ∏ c, t c ^ (M * N) b c := Finset.prod_congr rfl fun c _ => hp_zpow _ _ _
      _ = t b := by simp [hMN, Matrix.one_apply]
  have hστ : ∀ s, σ (τ s) = s := fun s => funext fun a => by
    calc ∏ b, (∏ c, s c ^ M b c) ^ N a b
        = ∏ c, ∏ b, s c ^ (N a b * M b c) := by
          trans ∏ b, ∏ c, s c ^ (M b c * N a b)
          · exact Finset.prod_congr rfl fun b _ => by
              rw [hprod_zpow]; exact Finset.prod_congr rfl fun c _ => (zpow_mul _ _ _).symm
          · rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun b _ => by rw [mul_comm]
      _ = ∏ c, s c ^ (N * M) a c := Finset.prod_congr rfl fun c _ => hp_zpow _ _ _
      _ = s a := by simp [hNM, Matrix.one_apply]
  have htw : ∀ s : Fin r → Kˣ, torUnit w₁' s = torUnit w₁ (τ s) := fun s =>
    Units.ext (Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp only [torUnit, diagUnit, Matrix.diagonal_apply_eq]; congr 1
        calc ∏ a, s a ^ (∑ b, w₁ i b * M b a)
            = ∏ a, ∏ b, s a ^ (M b a * w₁ i b) :=
              Finset.prod_congr rfl fun a _ => by
                rw [← hp_zpow]; exact Finset.prod_congr rfl fun b _ => by rw [mul_comm]
          _ = ∏ b, (∏ a, s a ^ M b a) ^ w₁ i b := by
              rw [Finset.prod_comm]
              exact Finset.prod_congr rfl fun b _ => by
                rw [hprod_zpow]; exact Finset.prod_congr rfl fun a _ => zpow_mul _ _ _
      · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij])
  have hspan' : ∀ y : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ a : Fin r, y a = ∑ i : Fin n, e i * w₁' i a := fun y => by
    obtain ⟨e, he⟩ := hM₁.2.2.2.1 (fun b => ∑ a, y a * N a b)
    refine ⟨e, fun a => ?_⟩
    calc y a = ∑ c, y c * (N * M) c a := by simp [hNM, Matrix.one_apply]
      _ = ∑ b, (∑ c, y c * N c b) * M b a := by
          simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ b, (∑ i, e i * w₁ i b) * M b a := Finset.sum_congr rfl fun b _ => by rw [he b]
      _ = ∑ i, e i * w₁' i a := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w₁', Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have htor' : ∀ s : Fin r → Kˣ, ∃ g ∈ G₁, g.val = (torUnit w₁' s).val := fun s => by
    obtain ⟨g, hg, hge⟩ := hM₁.2.2.2.2.1 (τ s)
    exact ⟨g, hg, hge.trans (congrArg Units.val (htw s)).symm⟩
  have hmax' : ∀ g ∈ G₁, (∀ s : Fin r → Kˣ, Commute g.val (torUnit w₁' s).val) →
      ∃ s : Fin r → Kˣ, g.val = (torUnit w₁' s).val := fun g hg hcomm => by
    obtain ⟨t, ht⟩ := hM₁.2.2.2.2.2.1 g hg fun t => by
      have := hcomm (σ t); rwa [htw, hτσ] at this
    exact ⟨σ t, ht.trans (congrArg Units.val (show torUnit w₁' (σ t) = torUnit w₁ t by rw [htw (σ t), hτσ t])).symm⟩
  obtain ⟨D', hD', hM'⟩ := RootS.mkData hM₁.1 hM₁.2.1 hM₁.2.2.1 hspan' htor' hmax'
  have hD'_eq : D' = R₀' := by
    ext ⟨α', β'⟩
    constructor
    · intro hmem
      obtain ⟨⟨hα'ne, u, hu⟩, hpair', g, hg, hgref⟩ := (hM'.2.2.2.2.2.2 α' β').mp hmem
      let α : Fin r → ℤ := fun b => ∑ a, N a b * α' a
      let β : Fin r → ℤ := fun b => ∑ a, M b a * β' a
      have hα_back : (fun a => ∑ b, M b a * α b) = α' := funext fun a => by
        calc ∑ b, M b a * (∑ c, N c b * α' c)
            = ∑ c, (N * M) c a * α' c := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [Matrix.mul_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun b _ => by ring
          _ = α' a := by simp [hNM, Matrix.one_apply]
      have hβ_back : (fun a => ∑ b, N a b * β b) = β' := funext fun a => by
        calc ∑ b, N a b * (∑ c, M b c * β' c)
            = ∑ c, (N * M) a c * β' c := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [Matrix.mul_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun b _ => by ring
          _ = β' a := by simp [hNM, Matrix.one_apply]
      have hα_ne : α ≠ 0 := fun h0 => hα'ne (funext fun a => by simp [← hα_back, h0])
      have hpin : SatakeData.pin G₁ w₁ α u := ⟨hu.1, fun i j hne => by
        have h1 := hu.2.1 i j hne
        funext b; change w₁ i b - w₁ j b = ∑ a, N a b * α' a
        have h2 : ∑ a, N a b * (w₁' i a - w₁' j a) = w₁ i b - w₁ j b := by
          simp_rw [w₁', ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          calc ∑ c, ∑ a, N a b * ((w₁ i c - w₁ j c) * M c a)
              = ∑ c, (w₁ i c - w₁ j c) * (M * N) c b := Finset.sum_congr rfl fun c _ => by
                rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
            _ = w₁ i b - w₁ j b := by simp [hMN, Matrix.one_apply]
        rw [← h2]; exact Finset.sum_congr rfl fun a _ => by rw [show w₁' i a - w₁' j a = α' a from congrFun h1 a], hu.2.2⟩
      have hpair : PinCheck.dot α β = 2 := by
        rw [← hpair']; simp only [PinCheck.dot, α, β]
        calc ∑ b, (∑ c, N c b * α' c) * (∑ a, M b a * β' a)
            = ∑ c, ∑ a, α' c * β' a * (N * M) c a := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ c, α' c * β' c := Finset.sum_congr rfl fun c _ => by simp [hNM, Matrix.one_apply]
      have href : ∀ t : Fin r → Kˣ, g.val * (torUnit w₁ t).val * g.inv =
          (torUnit w₁ (fun b => t b / (∏ c, t c ^ α c) ^ β b)).val := fun t => by
        have h1 := hgref (σ t)
        have htwt : SatakeData.tor w₁' (σ t) = (torUnit w₁ t).val := by
          change (torUnit w₁' (σ t)).val = (torUnit w₁ t).val; rw [htw (σ t), hτσ t]
        rw [htwt] at h1
        rw [h1]
        change (torUnit w₁' (fun a => σ t a / (∏ c, σ t c ^ α' c) ^ β' a)).val = _
        rw [htw]
        congr 2; funext b
        have hchi : ∏ a, σ t a ^ α' a = ∏ c, t c ^ α c := by
          calc ∏ a, (∏ c, t c ^ N a c) ^ α' a
              = ∏ c, ∏ a, t c ^ (N a c * α' a) := by
                trans ∏ a, ∏ c, t c ^ (N a c * α' a)
                · exact Finset.prod_congr rfl fun a _ => by
                    rw [hprod_zpow]; exact Finset.prod_congr rfl fun c _ => (zpow_mul _ _ _).symm
                · rw [Finset.prod_comm]
            _ = ∏ c, t c ^ α c := Finset.prod_congr rfl fun c _ => hp_zpow _ _ _
        simp_rw [hchi]
        change ∏ a, (σ t a / (∏ c, t c ^ α c) ^ β' a) ^ M b a = _
        have hdiv : (∏ a, (σ t a / (∏ c, t c ^ α c) ^ β' a) ^ M b a) =
            (∏ a, σ t a ^ M b a) / (∏ a, ((∏ c, t c ^ α c) ^ β' a) ^ M b a) := by
          rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun a _ => div_zpow _ _ _
        rw [hdiv, show ∏ a, σ t a ^ M b a = t b from congrFun (hτσ t) b]
        congr 1
        calc ∏ a, ((∏ c, t c ^ α c) ^ β' a) ^ M b a
            = ∏ a, (∏ c, t c ^ α c) ^ (M b a * β' a) :=
              Finset.prod_congr rfl fun a _ => by rw [← zpow_mul, mul_comm]
          _ = (∏ c, t c ^ α c) ^ β b := hp_zpow _ _ _
      have hαβ : (α, β) ∈ R₀ := (hM₁.2.2.2.2.2.2 α β).mpr ⟨⟨hα_ne, u, hpin⟩, hpair, g, hg, href⟩
      exact Finset.mem_image.mpr ⟨(α, β), hαβ, Prod.ext hα_back hβ_back⟩
    · intro hmem
      obtain ⟨⟨α, β⟩, hαβ, hp_eq⟩ := Finset.mem_image.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
      obtain ⟨⟨hαne, u, hu⟩, hpair, g, hg, hgref⟩ := (hM₁.2.2.2.2.2.2 α β).mp hαβ
      let α' : Fin r → ℤ := fun a => ∑ b, M b a * α b
      let β' : Fin r → ℤ := fun a => ∑ b, N a b * β b
      have hα'ne : α' ≠ 0 := fun h0 => hαne (funext fun b => by
        calc α b = ∑ c, α c * (M * N) c b := by simp [hMN, Matrix.one_apply]
          _ = ∑ a, N a b * α' a := by
              simp_rw [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              dsimp only [α']; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
          _ = 0 := by simp [h0])
      have hpin' : SatakeData.pin G₁ w₁' α' u := ⟨hu.1, fun i j hne => by
        have h1 := hu.2.1 i j hne
        funext a; simp only [w₁', α', Pi.sub_apply, ← Finset.sum_sub_distrib, ← sub_mul]
        exact Finset.sum_congr rfl fun b _ => by rw [show w₁ i b - w₁ j b = α b from congrFun h1 b, mul_comm], hu.2.2⟩
      have hpair' : PinCheck.dot α' β' = 2 := by
        rw [← hpair]; simp only [PinCheck.dot, α', β']
        calc ∑ a, (∑ b, M b a * α b) * (∑ c, N a c * β c)
            = ∑ b, ∑ c, α b * β c * (M * N) b c := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ b, α b * β b := Finset.sum_congr rfl fun b _ => by simp [hMN, Matrix.one_apply]
      have href' : ∀ s : Fin r → Kˣ, g.val * (torUnit w₁' s).val * g.inv =
          (torUnit w₁' (fun a => s a / (∏ c, s c ^ α' c) ^ β' a)).val := fun s => by
        rw [htw s]
        have hg_s := hgref (τ s)
        change g.val * (torUnit w₁ (τ s)).val * g.inv = (torUnit w₁ (fun b => τ s b / (∏ d, τ s d ^ α d) ^ β b)).val at hg_s
        rw [hg_s, htw]
        congr 2; funext b
        have hchi : ∏ c, s c ^ α' c = ∏ d, τ s d ^ α d := by
          calc ∏ c, s c ^ (∑ d, M d c * α d)
              = ∏ c, ∏ d, s c ^ (M d c * α d) := Finset.prod_congr rfl fun c _ => (hp_zpow _ _ _).symm
            _ = ∏ d, (∏ c, s c ^ M d c) ^ α d := by
                rw [Finset.prod_comm]
                exact Finset.prod_congr rfl fun d _ => by
                  rw [hprod_zpow]; exact Finset.prod_congr rfl fun c _ => zpow_mul _ _ _
        simp_rw [hchi]
        change τ s b / (∏ d, τ s d ^ α d) ^ β b =
          ∏ a, (s a / (∏ d, τ s d ^ α d) ^ β' a) ^ M b a
        have hdiv : (∏ a, (s a / (∏ d, τ s d ^ α d) ^ β' a) ^ M b a) =
            (∏ a, s a ^ M b a) / (∏ a, ((∏ d, τ s d ^ α d) ^ β' a) ^ M b a) := by
          rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun a _ => div_zpow _ _ _
        rw [hdiv]; congr 1
        calc (∏ d, τ s d ^ α d) ^ β b
            = (∏ d, τ s d ^ α d) ^ (∑ c, (M * N) b c * β c) := by simp [hMN, Matrix.one_apply]
          _ = (∏ d, τ s d ^ α d) ^ (∑ a, M b a * β' a) := by
              congr 1; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp only [β', Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
          _ = ∏ a, ((∏ d, τ s d ^ α d) ^ β' a) ^ M b a := by
              rw [← hp_zpow]; exact Finset.prod_congr rfl fun a _ => by rw [← zpow_mul, mul_comm]
      exact (hM'.2.2.2.2.2.2 α' β').mpr ⟨⟨hα'ne, u, hpin'⟩, hpair', g, hg, href'⟩
  rw [← hD'_eq]
  exact ⟨hD', hM'⟩

/-- Express `matPt (u x)` as polynomials in the forward entries `(u x).val` for any `RootMap` `u`,
via unipotence `(1 - (u x).val)^m = 0` and the finite geometric series. -/
private lemma rootMap_inv_poly {E : Type} [Field E] [IsAlgClosed E] {m r : ℕ}
    {G : Subgroup (Matrix (Fin m) (Fin m) E)ˣ} {T : TorusChart r G}
    {w : Fin m → Fin r → ℤ} {a : Fin r → ℤ}
    (ht : ∀ t, (T.t t).val = torUnit w t)
    {u : E → (Matrix (Fin m) (Fin m) E)ˣ}
    (ha_ne : a ≠ 0) (h0 : u 0 = 1) (hadd : ∀ x y, u (x + y) = u x * u y)
    (hmem : ∀ x, u x ∈ G)
    (hpoly : ∀ i j, ∃ p : Polynomial E, ∀ x, (u x).val i j = p.eval x)
    (htor : ∀ t x, T.t t * u x * (T.t t)⁻¹ = u ((wtEval a t : E) * x))
    (hne1 : u 1 ≠ 1) :
    ∃ invP : Bool × Fin m × Fin m → MvPolynomial (Fin m × Fin m) E,
      ∀ x i, eval (fun b => (u x).val b.1 b.2) (invP i) = matPt (u x) i := by
  have hu_rm_aux : ∃ p : (Matrix (Fin m) (Fin m) (Polynomial E))ˣ,
      (∀ x, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p = u x) ∧
      (∀ s x, torUnit w s * Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p * (torUnit w s)⁻¹ =
        Units.map ((Polynomial.evalRingHom ((∏ l, (s l : E) ^ a l) * x)).mapMatrix.toMonoidHom) p) := by
    choose pf hpf using hpoly
    let P : Matrix (Fin m) (Fin m) (Polynomial E) := Matrix.of pf
    have hP_ev : ∀ x, P.map (Polynomial.eval x) = (u x).val := fun x =>
      Matrix.ext fun i j => (hpf i j x).symm
    let Q : Matrix (Fin m) (Fin m) (Polynomial E) := P.map (fun q => q.comp (-Polynomial.X))
    have hmat_ev : ∀ (x : E) (A B : Matrix (Fin m) (Fin m) (Polynomial E)),
        (A * B).map (Polynomial.eval x) = A.map (Polynomial.eval x) * B.map (Polynomial.eval x) :=
      fun x A B => (Polynomial.evalRingHom x).mapMatrix.map_mul A B
    have hPQ : P * Q = 1 := Matrix.ext fun i j => Polynomial.funext fun x => by
      have h1 : (P * Q).map (Polynomial.eval x) = (u x).val * (u (-x)).val := by
        rw [hmat_ev, hP_ev x,
          show Q.map (Polynomial.eval x) = (u (-x)).val by
            rw [← hP_ev (-x)]; ext a b; simp [Q, Matrix.map_apply, Polynomial.eval_comp]]
      have hmul : (u x).val * (u (-x)).val = 1 := by
        change (u x * u (-x)).val = 1; rw [← hadd, add_neg_cancel, h0]; rfl
      have h2 := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (h1.trans hmul)
      simpa [Matrix.map_apply, Matrix.one_apply, apply_ite (Polynomial.eval x)] using h2
    have hQP : Q * P = 1 := Matrix.ext fun i j => Polynomial.funext fun x => by
      have h1 : (Q * P).map (Polynomial.eval x) = (u (-x)).val * (u x).val := by
        rw [hmat_ev, hP_ev x,
          show Q.map (Polynomial.eval x) = (u (-x)).val by
            rw [← hP_ev (-x)]; ext a b; simp [Q, Matrix.map_apply, Polynomial.eval_comp]]
      have hmul : (u (-x)).val * (u x).val = 1 := by
        change (u (-x) * u x).val = 1; rw [← hadd, neg_add_cancel, h0]; rfl
      have h2 := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (h1.trans hmul)
      simpa [Matrix.map_apply, Matrix.one_apply, apply_ite (Polynomial.eval x)] using h2
    refine ⟨⟨P, Q, hPQ, hQP⟩, fun x => Units.ext (hP_ev x), fun s x => ?_⟩
    have h1 := htor s x
    have hts : T.t s = torUnit w s := Units.ext (ht s)
    rw [hts] at h1
    have hwt : (wtEval a s : E) = ∏ l : Fin r, (s l : E) ^ a l := by
      change (Units.coeHom E) (∏ l, s l ^ a l) = _
      rw [map_prod]; exact Finset.prod_congr rfl fun l _ => Units.val_zpow_eq_zpow_val _ _
    rw [hwt] at h1
    have hux : Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) ⟨P, Q, hPQ, hQP⟩ = u x :=
      Units.ext (hP_ev x)
    have hux' : Units.map ((Polynomial.evalRingHom ((∏ l, (s l : E) ^ a l) * x)).mapMatrix.toMonoidHom) ⟨P, Q, hPQ, hQP⟩ =
        u ((∏ l, (s l : E) ^ a l) * x) := Units.ext (hP_ev _)
    rw [hux, hux']; exact h1
  obtain ⟨p_u, hp_ev, hp_wt⟩ := hu_rm_aux
  have hp0 : p_u.val.map (Polynomial.eval 0) = 1 := by simpa using congrArg Units.val ((hp_ev 0).trans h0)
  have hp_ne : ∃ x : E, p_u.val.map (Polynomial.eval x) ≠ 1 :=
    ⟨1, fun h1 => hne1 (Units.ext ((congrArg Units.val (hp_ev 1)).symm.trans h1))⟩
  classical
  let v0 : Valuation E (WithZero (Multiplicative ℤ)) :=
    { toFun := fun x => if x = 0 then 0 else 1
      map_zero' := ite_eq_left rfl
      map_one' := ite_eq_right one_ne_zero
      map_mul' := fun a b => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, mul_eq_zero]
      map_add_le_max' := fun a b => by
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a + b = 0 <;> simp [ha, hb, hab] }
  have hwt_u := (scale_poly_unit_to_oe v0 w a ha_ne p_u hp0 hp_ne hp_wt).1
  have hstep : ∀ x : E, ∀ l c : Fin m, (1 - (u x).val) l c ≠ 0 →
      ∃ d : ℕ, 0 < d ∧ w l - w c = (d : ℤ) • a := fun x l c h2' => by
    have h2p : (p_u.val l c).eval x ≠ (if l = c then 1 else 0) := fun heq => by
      have hM := congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.val l c) (hp_ev x)
      simp only [Matrix.sub_apply, Matrix.one_apply] at h2'
      apply h2'; rw [← hM]
      have hM' : (Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) p_u).val l c = (p_u.val l c).eval x := rfl
      rw [hM']; exact sub_eq_zero.mpr heq.symm
    by_contra hall; push Not at hall
    apply h2p; rw [Polynomial.eval_eq_sum]
    have hsub : (p_u.val l c).support ⊆ {0} := fun d hd => by
      rw [Finset.mem_singleton]; by_contra hd0
      exact hall d (Nat.pos_of_ne_zero hd0) (hwt_u l c d (Polynomial.mem_support_iff.mp hd)).1
    change (∑ d ∈ (p_u.val l c).support, (p_u.val l c).coeff d * x ^ d) = _
    rw [Finset.sum_subset hsub (fun d _ hd => by simp [Polynomial.notMem_support_iff.mp hd]), Finset.sum_singleton]
    simp only [pow_zero, mul_one]
    by_cases hc0 : (p_u.val l c).coeff 0 = 0
    · rw [hc0]; by_cases hlc : l = c
      · subst hlc; have h00 := congrArg (fun M : Matrix (Fin m) (Fin m) E => M l l) hp0
        simp only [Matrix.map_apply, ← Polynomial.coeff_zero_eq_eval_zero, Matrix.one_apply_eq, hc0] at h00
        exact (zero_ne_one h00).elim
      · simp [hlc]
    · obtain ⟨hlc, h10⟩ := (hwt_u l c 0 hc0).2 rfl
      subst hlc; simpa using h10
  have hchain : ∀ (x : E) (k : ℕ) (r c : Fin m), ((1 - (u x).val) ^ k) r c ≠ 0 →
      ∃ seq : Fin (k + 1) → Fin m, seq 0 = r ∧ seq (Fin.last k) = c ∧
        ∀ t : Fin k, ∃ d : ℕ, 0 < d ∧ w (seq t.castSucc) - w (seq t.succ) = (d : ℤ) • a := fun x k => by
    induction k with
    | zero =>
      intro r c h; rw [pow_zero] at h
      have hrc : r = c := by by_contra hn; exact h (Matrix.one_apply_ne hn)
      exact ⟨fun _ => r, rfl, hrc, fun t => Fin.elim0 t⟩
    | succ k ih =>
      intro r c h; rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨s', hs0, hsL, hst⟩ := ih r l (left_ne_zero_of_mul hl)
      obtain ⟨d₂, hd₂, hw₂⟩ := hstep x l c (right_ne_zero_of_mul hl)
      refine ⟨Fin.snoc s' c, by simp [hs0], by simp, fun t => ?_⟩
      rcases Fin.eq_castSucc_or_eq_last t with ⟨t', ht'⟩ | ht'
      · rw [ht']
        obtain ⟨d₁, hd₁, hdt⟩ := hst t'
        refine ⟨d₁, hd₁, ?_⟩
        rw [Fin.snoc_castSucc, show t'.castSucc.succ = t'.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        exact hdt
      · rw [ht']; refine ⟨d₂, hd₂, ?_⟩
        simpa [Fin.snoc_castSucc, Fin.snoc_last, hsL] using hw₂
  have hNm : ∀ x : E, (1 - (u x).val) ^ m = 0 := fun x => Matrix.ext fun r c => by
    by_contra hne
    obtain ⟨seq, _, _, hst⟩ := hchain x m r c hne
    have hnot_inj : ¬ Function.Injective seq := fun hinj => by
      have := Fintype.card_le_of_injective seq hinj; simp at this
    have hex_dup : ∃ t₁ t₂ : Fin (m + 1), t₁ ≠ t₂ ∧ seq t₁ = seq t₂ := by
      by_contra hall; push Not at hall
      exact hnot_inj fun i j hij => by by_contra h; exact hall i j h hij
    obtain ⟨t₁, t₂, hne_t, heq_t⟩ := hex_dup
    have hno : ∀ {i j : Fin (m + 1)}, i < j → seq i = seq j → False := fun {i j} hij hseq => by
      have htele : ∀ (s len : ℕ) (hs : s + len ≤ m),
          ∃ d : ℕ, (0 < len → 0 < d) ∧
            w (seq ⟨s, by omega⟩) - w (seq ⟨s + len, by omega⟩) = (d : ℤ) • a := fun s len => by
        induction len with
        | zero => intro _; exact ⟨0, fun h => (Nat.lt_irrefl 0 h).elim, by simp⟩
        | succ len ih =>
          intro hs
          obtain ⟨d₁, _, hw₁⟩ := ih (by omega)
          obtain ⟨d₂, hd₂, hw₂⟩ := hst ⟨s + len, by omega⟩
          refine ⟨d₁ + d₂, fun _ => by omega, ?_⟩
          rw [Nat.cast_add, add_smul, ← hw₁, ← hw₂]
          change _ = (w (seq ⟨s, by omega⟩) - w (seq ⟨s + len, by omega⟩)) +
            (w (seq ⟨s + len, by omega⟩) - w (seq ⟨s + len + 1, by omega⟩))
          abel
      obtain ⟨d, hd, hdw⟩ := htele i.val (j.val - i.val) (by omega)
      have hij_val : i.val < j.val := hij
      have hd0 : 0 < d := hd (by omega)
      have hseq' : seq ⟨i.val + (j.val - i.val), by omega⟩ = seq i := by
        have : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (m + 1)) = j :=
          Fin.ext (show i.val + (j.val - i.val) = j.val by omega)
        rw [this, hseq]
      rw [hseq', sub_self] at hdw
      have := (smul_eq_zero.mp hdw.symm).resolve_right ha_ne; omega
    rcases lt_or_gt_of_ne hne_t with h | h
    · exact hno h heq_t
    · exact hno h heq_t.symm
  have hgeom : ∀ x : E, (u x).inv = ∑ k ∈ Finset.range m, (1 - (u x).val) ^ k := fun x => by
    let N := 1 - (u x).val
    let S := ∑ k ∈ Finset.range m, N ^ k
    have hgs : ∀ d : ℕ, (1 - N) * ∑ k ∈ Finset.range d, N ^ k = 1 - N ^ d := fun d => by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']; abel
    have hmul : (u x).val * S = 1 := by
      have h1 : (u x).val = 1 - N := by dsimp only [N]; abel
      rw [h1, hgs m, hNm x, sub_zero]
    have hinv_eq : (u x).inv = S := by
      rw [← Matrix.one_mul S, ← (u x).inv_val, Matrix.mul_assoc, hmul, Matrix.mul_one]
    exact hinv_eq
  let Nmat : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E) :=
    Matrix.of fun r c => (if r = c then 1 else 0) - X (r, c)
  let invP : Bool × Fin m × Fin m → MvPolynomial (Fin m × Fin m) E := fun k =>
    if k.1 then X k.2 else (∑ t ∈ Finset.range m, Nmat ^ t) k.2.1 k.2.2
  refine ⟨invP, fun x ⟨bl, r, c⟩ => ?_⟩
  cases bl
  · simp only [invP, Bool.false_eq_true, ite_false, matPt]
    rw [hgeom x]
    have hmap : ∀ (A B : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E)),
        (A * B).map (eval fun b => (u x).val b.1 b.2) =
          A.map (eval fun b => (u x).val b.1 b.2) * B.map (eval fun b => (u x).val b.1 b.2) :=
      fun A B => Matrix.ext fun i j => by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    have hpow : ∀ t : ℕ, (Nmat ^ t).map (eval fun b => (u x).val b.1 b.2) = (1 - (u x).val) ^ t := fun t => by
      induction t with
      | zero => ext i j; simp [Matrix.one_apply, apply_ite (eval fun b : Fin m × Fin m => (u x).val b.1 b.2)]
      | succ t ih =>
        rw [pow_succ, hmap, ih, pow_succ]
        congr 1; ext i j; simp [Nmat, Matrix.one_apply, apply_ite (eval fun b : Fin m × Fin m => (u x).val b.1 b.2)]
    have hsum : (∑ t ∈ Finset.range m, Nmat ^ t).map (eval fun b => (u x).val b.1 b.2) =
        ∑ t ∈ Finset.range m, (1 - (u x).val) ^ t := by
      ext i j; simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun t _ => congrArg (fun M : Matrix _ _ E => M i j) (hpow t)
    exact congrArg (fun M : Matrix _ _ E => M r c) hsum
  · simp [invP, matPt]

/-- If a bi-polynomial isomorphism `φ' : G₁E ≃* G₂'` matches split tori `torUnit w₁' s ↦ torUnit w₂ s`,
then their root data are identical: **`R₀' = R₂`**. -/
theorem same_root_datum_of_bipoly
    {E : Type} [Field E] [IsAlgClosed E] {n m r : ℕ}
    (G₁E : Subgroup (Matrix (Fin n) (Fin n) E)ˣ)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (w₁' : Fin n → Fin r → ℤ) (R₀' : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (w₂ : Fin m → Fin r → ℤ) (R₂ : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (hD₀ : RootS.Data R₀') (hD₂ : RootS.Data R₂)
    (hM₁ : PinBundle.Model G₁E w₁' R₀')
    (hM₂ : PinBundle.Model G₂' w₂ R₂)
    (φ' : G₁E ≃* G₂')
    (f_E : Bool × Fin m × Fin m → MvPolynomial (Bool × Fin n × Fin n) E)
    (h_E : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin m × Fin m) E)
    (hf_eq : ∀ (x : G₁E) i, matPt (φ' x).val i = eval (matPt x.val) (f_E i))
    (hh_eq : ∀ (y : G₂') i, matPt (φ'.symm y).val i = eval (matPt y.val) (h_E i))
    (hT : ∀ s : Fin r → Eˣ, ∀ g : G₁E, g.val = torUnit w₁' s → (φ' g).val = torUnit w₂ s) :
    R₀' = R₂ := by
  classical
  have hrm_trans : ∀ {a : Fin r → ℤ} {T₁ : TorusChart r G₁E} {T₂ : TorusChart r G₂'}
      (ht₁ : ∀ t, (T₁.t t).val = torUnit w₁' t) (ht₂ : ∀ t, (T₂.t t).val = torUnit w₂ t)
      {u : E → (Matrix (Fin n) (Fin n) E)ˣ} (hu : RootMap T₁ G₁E a u),
      RootMap T₂ G₂' a (fun x => (φ' ⟨u x, hu.2.2.2.1 x⟩).val) := by
    intro a T₁ T₂ ht₁ ht₂ u hu
    refine ⟨hu.1, ?_, ?_, fun x => (φ' _).2, ?_, ?_, ?_⟩
    · have h0 : (⟨u 0, hu.2.2.2.1 0⟩ : G₁E) = 1 := Subtype.ext hu.2.1
      change (φ' ⟨u 0, hu.2.2.2.1 0⟩).val = 1; rw [h0, map_one]; rfl
    · intro x y
      have hm : (⟨u (x + y), hu.2.2.2.1 (x + y)⟩ : G₁E) =
          ⟨u x, hu.2.2.2.1 x⟩ * ⟨u y, hu.2.2.2.1 y⟩ := Subtype.ext (hu.2.2.1 x y)
      change (φ' _).val = (φ' _).val * (φ' _).val; rw [hm, map_mul]; rfl
    · intro i j
      obtain ⟨p_E, hp_ev, _⟩ := rootMap_poly_equivariant ht₁ hu
      let sub : Bool × Fin n × Fin n → Polynomial E := fun k =>
        if k.1 then p_E.val k.2.1 k.2.2 else p_E.inv k.2.1 k.2.2
      refine ⟨MvPolynomial.eval₂ Polynomial.C sub (f_E (true, i, j)), fun x => ?_⟩
      have h1 := hf_eq ⟨u x, hu.2.2.2.1 x⟩ (true, i, j)
      change (φ' ⟨u x, hu.2.2.2.1 x⟩).val.val i j = _ at h1
      rw [h1]
      have hhom := MvPolynomial.hom_eval₂ (f_E (true, i, j)) Polynomial.C (Polynomial.evalRingHom x) sub
      rw [show (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id E from
        RingHom.ext fun r => by simp] at hhom
      rw [show Polynomial.eval x (MvPolynomial.eval₂ Polynomial.C sub (f_E (true, i, j))) =
        Polynomial.evalRingHom x (MvPolynomial.eval₂ Polynomial.C sub (f_E (true, i, j))) from rfl, hhom]
      refine congrArg (fun f => eval f (f_E (true, i, j))) (funext fun k => ?_)
      have hpk := hp_ev x
      rcases k with ⟨bl, r0, c0⟩; cases bl
      · have := congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.inv r0 c0) hpk
        simpa [matPt, sub] using this.symm
      · have := congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.val r0 c0) hpk
        simpa [matPt, sub] using this.symm
    · obtain ⟨q, hq⟩ := hu.2.2.2.2.2.1
      have hpoly2 : ∀ i j, ∃ p : Polynomial E, ∀ x, (φ' ⟨u x, hu.2.2.2.1 x⟩).val.val i j = p.eval x := by
        intro i j
        obtain ⟨p_E, hp_ev, _⟩ := rootMap_poly_equivariant ht₁ hu
        let sub : Bool × Fin n × Fin n → Polynomial E := fun k =>
          if k.1 then p_E.val k.2.1 k.2.2 else p_E.inv k.2.1 k.2.2
        refine ⟨MvPolynomial.eval₂ Polynomial.C sub (f_E (true, i, j)), fun x => ?_⟩
        have h1 := hf_eq ⟨u x, hu.2.2.2.1 x⟩ (true, i, j)
        simp only [matPt, ite_true] at h1
        rw [h1]
        have hhom := MvPolynomial.hom_eval₂ (f_E (true, i, j)) Polynomial.C (Polynomial.evalRingHom x) sub
        rw [show (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id E from
          RingHom.ext fun r => by simp] at hhom
        rw [show Polynomial.eval x (MvPolynomial.eval₂ Polynomial.C sub (f_E (true, i, j))) =
          Polynomial.evalRingHom x (MvPolynomial.eval₂ Polynomial.C sub (f_E (true, i, j))) from rfl, hhom]
        refine congrArg (fun f => eval f (f_E (true, i, j))) (funext fun k => ?_)
        have hpk := hp_ev x
        rcases k with ⟨bl, r0, c0⟩; cases bl
        · simpa [matPt, sub] using (congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.inv r0 c0) hpk).symm
        · simpa [matPt, sub] using (congrArg (fun M : (Matrix (Fin n) (Fin n) E)ˣ => M.val r0 c0) hpk).symm
      have hne1 : (φ' ⟨u 1, hu.2.2.2.1 1⟩).val ≠ 1 := fun h1 => by
        have hφ : φ' ⟨u 1, hu.2.2.2.1 1⟩ = φ' 1 := Subtype.ext (by rw [map_one]; exact h1)
        have hu1 : u 1 = 1 := congrArg (fun g : G₁E => g.val) (φ'.injective hφ)
        have h1' : (fun b : Fin n × Fin n => (u 1).val b.1 b.2) = fun b => (u 0).val b.1 b.2 := by
          rw [hu1, hu.2.1]
        exact one_ne_zero ((hq 1).symm.trans (by simpa [h1'] using hq 0))
      have htor2 : ∀ t x, T₂.t t * (φ' ⟨u x, hu.2.2.2.1 x⟩).val * (T₂.t t)⁻¹ =
          (φ' ⟨u ((wtEval a t : E) * x), hu.2.2.2.1 _⟩).val := fun t x => by
        have hts : φ' ⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ = ⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ :=
          Subtype.ext ((hT t _ (Units.ext (ht₁ t))).trans (Units.ext (ht₂ t)).symm)
        have h1 : (⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ : G₁E) * ⟨u x, hu.2.2.2.1 x⟩ *
            (⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ : G₁E)⁻¹ =
            ⟨u ((wtEval a t : E) * x), hu.2.2.2.1 _⟩ := Subtype.ext (hu.2.2.2.2.2.2 t x)
        have h2 : φ' (⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ * ⟨u x, hu.2.2.2.1 x⟩ *
            (⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ : G₁E)⁻¹) =
            φ' ⟨u ((wtEval a t : E) * x), hu.2.2.2.1 _⟩ := congrArg φ' h1
        simp only [map_mul, map_inv, hts] at h2
        exact congrArg (fun g : G₂' => g.val) h2
      obtain ⟨invP, hinvP⟩ := rootMap_inv_poly ht₂ hu.1
        (show (φ' ⟨u 0, hu.2.2.2.1 0⟩).val = 1 by rw [show (⟨u 0, hu.2.2.2.1 0⟩ : G₁E) = 1 from Subtype.ext hu.2.1, map_one]; rfl)
        (fun x y => by rw [show (⟨u (x + y), hu.2.2.2.1 _⟩ : G₁E) = ⟨u x, hu.2.2.2.1 x⟩ * ⟨u y, hu.2.2.2.1 y⟩ from Subtype.ext (hu.2.2.1 x y), map_mul]; rfl)
        (fun x => (φ' _).2) hpoly2 htor2 hne1
      refine ⟨MvPolynomial.eval₂ (MvPolynomial.C : E →+* MvPolynomial (Fin m × Fin m) E)
        (fun b : Fin n × Fin n => MvPolynomial.eval₂ (MvPolynomial.C : E →+* MvPolynomial (Fin m × Fin m) E) invP (h_E (true, b.1, b.2))) q,
        fun x => ?_⟩
      have hhom1 := MvPolynomial.hom_eval₂ q
        (MvPolynomial.C : E →+* MvPolynomial (Fin m × Fin m) E)
        (eval fun b : Fin m × Fin m => (φ' ⟨u x, hu.2.2.2.1 x⟩).val.val b.1 b.2)
        (fun b : Fin n × Fin n => MvPolynomial.eval₂ (MvPolynomial.C : E →+* MvPolynomial (Fin m × Fin m) E) invP (h_E (true, b.1, b.2)))
      rw [show (eval _).comp (MvPolynomial.C : E →+* MvPolynomial (Fin m × Fin m) E) =
        RingHom.id E from RingHom.ext fun r => by simp] at hhom1
      rw [hhom1]
      have harg : (fun b : Fin n × Fin n => eval (fun b' => (φ' ⟨u x, hu.2.2.2.1 x⟩).val.val b'.1 b'.2)
          (MvPolynomial.eval₂ (MvPolynomial.C : E →+* MvPolynomial (Fin m × Fin m) E) invP (h_E (true, b.1, b.2)))) =
          fun b => (u x).val b.1 b.2 := funext fun b => by
        have hhom2 := MvPolynomial.hom_eval₂ (h_E (true, b.1, b.2))
          (MvPolynomial.C : E →+* MvPolynomial (Fin m × Fin m) E)
          (eval fun b' => (φ' ⟨u x, hu.2.2.2.1 x⟩).val.val b'.1 b'.2) invP
        rw [show (eval _).comp (MvPolynomial.C : E →+* MvPolynomial (Fin m × Fin m) E) =
          RingHom.id E from RingHom.ext fun r => by simp] at hhom2
        rw [hhom2, show (fun c => eval _ (invP c)) = matPt (φ' ⟨u x, hu.2.2.2.1 x⟩).val from funext (hinvP x)]
        have h1 := hh_eq (φ' ⟨u x, hu.2.2.2.1 x⟩) (true, b.1, b.2)
        rw [MulEquiv.symm_apply_apply] at h1; exact h1.symm
      rw [harg]; exact hq x
    · intro t x
      have hts : φ' ⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ = ⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ :=
        Subtype.ext ((hT t _ (Units.ext (ht₁ t))).trans (Units.ext (ht₂ t)).symm)
      have h1 : (⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ : G₁E) * ⟨u x, hu.2.2.2.1 x⟩ *
          (⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ : G₁E)⁻¹ =
          ⟨u ((wtEval a t : E) * x), hu.2.2.2.1 _⟩ := Subtype.ext (hu.2.2.2.2.2.2 t x)
      have h2 := congrArg φ' h1
      simp only [map_mul, map_inv, hts] at h2
      exact congrArg Subtype.val h2
  ext ⟨α, β⟩
  constructor
  · intro hαβ
    obtain ⟨T₁, ht₁⟩ := PinLines.torus hM₁
    obtain ⟨T₂, ht₂⟩ := PinLines.torus hM₂
    obtain ⟨⟨hαne, u₁, hu₁⟩, hpair, g₁, hg₁, hg₁ref⟩ := (hM₁.2.2.2.2.2.2 α β).mp hαβ
    obtain ⟨U₁, V₁, hFP₁⟩ := PinFlag.model_pair hM₁ ht₁ hαβ hu₁
    have hu₂ := hrm_trans ht₁ ht₂ hFP₁.pos
    have hroot₂ : α ≠ 0 ∧ ∃ u, Orbit4.pinning G₂' w₂ α u := by
      refine ⟨hαne, ?_⟩
      obtain ⟨A, hA_ne, hA_wt, hspan⟩ := FL.tangent_range_span hu₂ (PinLines.full (PinLines.geom hM₂) hu₂)
      have hA_t : A ∈ FL.tangent (FL.posStream T₂ G₂' α) := by
        rw [hspan]; exact Submodule.subset_span (Set.mem_singleton A)
      exact ⟨A, (PinLines.pin_iff ht₂).mpr ⟨hA_ne, FL.tangent_mono (FL.posStream_le T₂ G₂' α) hA_t, hA_wt⟩⟩
    have htor₁_mem : ∀ t : Fin r → Eˣ, torUnit w₁' t ∈ G₁E := fun t => by
      obtain ⟨q, hq, hqe⟩ := hM₁.2.2.2.2.1 t; rwa [show torUnit w₁' t = q from Units.ext hqe.symm]
    exact (hM₂.2.2.2.2.2.2 α β).mpr ⟨hroot₂, hpair, (φ' ⟨g₁, hg₁⟩).val, (φ' ⟨g₁, hg₁⟩).2, fun t => by
      have h1 : (⟨g₁, hg₁⟩ : G₁E) * ⟨torUnit w₁' t, htor₁_mem t⟩ * (⟨g₁, hg₁⟩ : G₁E)⁻¹ =
          ⟨torUnit w₁' (fun i => t i / (∏ j, t j ^ α j) ^ β i), htor₁_mem _⟩ :=
        Subtype.ext (Units.ext (hg₁ref t))
      have h2 := congrArg φ' h1
      simp only [map_mul, map_inv] at h2
      have hL : (φ' ⟨g₁, hg₁⟩).val * torUnit w₂ t * ((φ' ⟨g₁, hg₁⟩).val)⁻¹ =
          torUnit w₂ (fun i => t i / (∏ j, t j ^ α j) ^ β i) := by
        have hval := congrArg Subtype.val h2
        change (φ' ⟨g₁, hg₁⟩).val * (φ' ⟨torUnit w₁' t, htor₁_mem t⟩).val *
          ((φ' ⟨g₁, hg₁⟩).val)⁻¹ = (φ' ⟨torUnit w₁' _, htor₁_mem _⟩).val at hval
        rwa [hT t ⟨torUnit w₁' t, htor₁_mem t⟩ rfl, hT _ ⟨torUnit w₁' _, htor₁_mem _⟩ rfl] at hval
      exact congrArg Units.val hL⟩
  · intro hαβ
    obtain ⟨T₁, ht₁⟩ := PinLines.torus hM₁
    obtain ⟨T₂, ht₂⟩ := PinLines.torus hM₂
    obtain ⟨⟨hαne, u₂, hu₂⟩, hpair, g₂, hg₂, hg₂ref⟩ := (hM₂.2.2.2.2.2.2 α β).mp hαβ
    obtain ⟨U₂, V₂, hFP₂⟩ := PinFlag.model_pair hM₂ ht₂ hαβ hu₂
    have hT_inv : ∀ s : Fin r → Eˣ, ∀ g : G₂', g.val = torUnit w₂ s → (φ'.symm g).val = torUnit w₁' s := by
      intro s g hg
      have htor₁_mem : torUnit w₁' s ∈ G₁E := by
        obtain ⟨q, hq, hqe⟩ := hM₁.2.2.2.2.1 s; rwa [show torUnit w₁' s = q from Units.ext hqe.symm]
      have h1 : φ' ⟨torUnit w₁' s, htor₁_mem⟩ = g := Subtype.ext ((hT s _ rfl).trans hg.symm)
      exact congrArg Subtype.val (φ'.symm_apply_eq.mpr h1.symm)
    have hrm_back : RootMap T₁ G₁E α (fun x => (φ'.symm (U₂ x)).val) := by
      refine ⟨hFP₂.pos.1, ?_, ?_, fun x => (φ'.symm _).2, ?_, ?_, ?_⟩
      · have h0 : U₂ 0 = 1 := Subtype.ext hFP₂.pos.2.1
        change (φ'.symm (U₂ 0)).val = 1; rw [h0, map_one]; rfl
      · intro x y
        have hm : U₂ (x + y) = U₂ x * U₂ y := Subtype.ext (hFP₂.pos.2.2.1 x y)
        change (φ'.symm (U₂ (x + y))).val = (φ'.symm (U₂ x)).val * (φ'.symm (U₂ y)).val
        rw [hm, map_mul]; rfl
      · intro i j
        obtain ⟨p_E, hp_ev, _⟩ := rootMap_poly_equivariant ht₂ hFP₂.pos
        let sub : Bool × Fin m × Fin m → Polynomial E := fun k =>
          if k.1 then p_E.val k.2.1 k.2.2 else p_E.inv k.2.1 k.2.2
        refine ⟨MvPolynomial.eval₂ Polynomial.C sub (h_E (true, i, j)), fun x => ?_⟩
        have h1 := hh_eq (U₂ x) (true, i, j)
        change (φ'.symm (U₂ x)).val.val i j = _ at h1
        rw [h1]
        have hhom := MvPolynomial.hom_eval₂ (h_E (true, i, j)) Polynomial.C (Polynomial.evalRingHom x) sub
        rw [show (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id E from
          RingHom.ext fun r => by simp] at hhom
        rw [show Polynomial.eval x (MvPolynomial.eval₂ Polynomial.C sub (h_E (true, i, j))) =
          Polynomial.evalRingHom x (MvPolynomial.eval₂ Polynomial.C sub (h_E (true, i, j))) from rfl, hhom]
        refine congrArg (fun f => eval f (h_E (true, i, j))) (funext fun k => ?_)
        have hpk := hp_ev x
        rcases k with ⟨bl, r0, c0⟩; cases bl
        · have := congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.inv r0 c0) hpk
          simpa [matPt, sub] using this.symm
        · have := congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.val r0 c0) hpk
          simpa [matPt, sub] using this.symm
      · obtain ⟨q, hq⟩ := hFP₂.pos.2.2.2.2.2.1
        have hpoly1 : ∀ i j, ∃ p : Polynomial E, ∀ x, (φ'.symm (U₂ x)).val.val i j = p.eval x := by
          intro i j
          obtain ⟨p_E, hp_ev, _⟩ := rootMap_poly_equivariant ht₂ hFP₂.pos
          let sub : Bool × Fin m × Fin m → Polynomial E := fun k =>
            if k.1 then p_E.val k.2.1 k.2.2 else p_E.inv k.2.1 k.2.2
          refine ⟨MvPolynomial.eval₂ Polynomial.C sub (h_E (true, i, j)), fun x => ?_⟩
          have h1 := hh_eq (U₂ x) (true, i, j)
          simp only [matPt, ite_true] at h1
          rw [h1]
          have hhom := MvPolynomial.hom_eval₂ (h_E (true, i, j)) Polynomial.C (Polynomial.evalRingHom x) sub
          rw [show (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id E from
            RingHom.ext fun r => by simp] at hhom
          rw [show Polynomial.eval x (MvPolynomial.eval₂ Polynomial.C sub (h_E (true, i, j))) =
            Polynomial.evalRingHom x (MvPolynomial.eval₂ Polynomial.C sub (h_E (true, i, j))) from rfl, hhom]
          refine congrArg (fun f => eval f (h_E (true, i, j))) (funext fun k => ?_)
          have hpk := hp_ev x
          rcases k with ⟨bl, r0, c0⟩; cases bl
          · simpa [matPt, sub] using (congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.inv r0 c0) hpk).symm
          · simpa [matPt, sub] using (congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.val r0 c0) hpk).symm
        have hne1 : (φ'.symm (U₂ 1)).val ≠ 1 := fun h1 => by
          have hφ : φ'.symm (U₂ 1) = φ'.symm 1 := Subtype.ext (by rw [map_one]; exact h1)
          have hu1 : (U₂ 1).val = 1 := congrArg (fun g : G₂' => g.val) (φ'.symm.injective hφ)
          have h1' : (fun b : Fin m × Fin m => (U₂ 1).val.val b.1 b.2) = fun b => (U₂ 0).val.val b.1 b.2 := by
            have hu0 : (U₂ 0).val = 1 := hFP₂.pos.2.1
            rw [hu1, hu0]
          exact one_ne_zero ((hq 1).symm.trans (by simpa [h1'] using hq 0))
        have htor1 : ∀ t x, T₁.t t * (φ'.symm (U₂ x)).val * (T₁.t t)⁻¹ =
            (φ'.symm (U₂ ((wtEval α t : E) * x))).val := fun t x => by
          have hts : φ'.symm ⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ = ⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ :=
            Subtype.ext ((hT_inv t _ (Units.ext (ht₂ t))).trans (Units.ext (ht₁ t)).symm)
          have h1 : (⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ : G₂') * U₂ x *
              (⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ : G₂')⁻¹ =
              U₂ ((wtEval α t : E) * x) := Subtype.ext (hFP₂.pos.2.2.2.2.2.2 t x)
          have h2 : φ'.symm (⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ * U₂ x *
              (⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ : G₂')⁻¹) =
              φ'.symm (U₂ ((wtEval α t : E) * x)) := congrArg φ'.symm h1
          simp only [map_mul, map_inv, hts] at h2
          exact congrArg (fun g : G₁E => g.val) h2
        obtain ⟨invP, hinvP⟩ := rootMap_inv_poly ht₁ hFP₂.pos.1
          (show (φ'.symm (U₂ 0)).val = 1 by rw [show U₂ 0 = 1 from Subtype.ext hFP₂.pos.2.1, map_one]; rfl)
          (fun x y => by rw [show U₂ (x + y) = U₂ x * U₂ y from Subtype.ext (hFP₂.pos.2.2.1 x y), map_mul]; rfl)
          (fun x => (φ'.symm _).2) hpoly1 htor1 hne1
        refine ⟨MvPolynomial.eval₂ (MvPolynomial.C : E →+* MvPolynomial (Fin n × Fin n) E)
          (fun b : Fin m × Fin m => MvPolynomial.eval₂ (MvPolynomial.C : E →+* MvPolynomial (Fin n × Fin n) E) invP (f_E (true, b.1, b.2))) q,
          fun x => ?_⟩
        have hhom1 := MvPolynomial.hom_eval₂ q
          (MvPolynomial.C : E →+* MvPolynomial (Fin n × Fin n) E)
          (eval fun b : Fin n × Fin n => (φ'.symm (U₂ x)).val.val b.1 b.2)
          (fun b : Fin m × Fin m => MvPolynomial.eval₂ (MvPolynomial.C : E →+* MvPolynomial (Fin n × Fin n) E) invP (f_E (true, b.1, b.2)))
        rw [show (eval _).comp (MvPolynomial.C : E →+* MvPolynomial (Fin n × Fin n) E) =
          RingHom.id E from RingHom.ext fun r => by simp] at hhom1
        rw [hhom1]
        have harg : (fun b : Fin m × Fin m => eval (fun b' => (φ'.symm (U₂ x)).val.val b'.1 b'.2)
            (MvPolynomial.eval₂ (MvPolynomial.C : E →+* MvPolynomial (Fin n × Fin n) E) invP (f_E (true, b.1, b.2)))) =
            fun b => (U₂ x).val.val b.1 b.2 := funext fun b => by
          have hhom2 := MvPolynomial.hom_eval₂ (f_E (true, b.1, b.2))
            (MvPolynomial.C : E →+* MvPolynomial (Fin n × Fin n) E)
            (eval fun b' => (φ'.symm (U₂ x)).val.val b'.1 b'.2) invP
          rw [show (eval _).comp (MvPolynomial.C : E →+* MvPolynomial (Fin n × Fin n) E) =
            RingHom.id E from RingHom.ext fun r => by simp] at hhom2
          rw [hhom2, show (fun c => eval _ (invP c)) = matPt (φ'.symm (U₂ x)).val from funext (hinvP x)]
          have h1 := hf_eq (φ'.symm (U₂ x)) (true, b.1, b.2)
          rw [MulEquiv.apply_symm_apply] at h1; exact h1.symm
        rw [harg]; exact hq x
      · intro t x
        have hts : φ'.symm ⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ = ⟨T₁.t t, T₁.inside ⟨t, rfl⟩⟩ :=
          Subtype.ext ((hT_inv t _ (Units.ext (ht₂ t))).trans (Units.ext (ht₁ t)).symm)
        have h1 : (⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ : G₂') * U₂ x *
            (⟨T₂.t t, T₂.inside ⟨t, rfl⟩⟩ : G₂')⁻¹ =
            U₂ ((wtEval α t : E) * x) := Subtype.ext (hFP₂.pos.2.2.2.2.2.2 t x)
        have h2 := congrArg φ'.symm h1
        simp only [map_mul, map_inv, hts] at h2
        exact congrArg Subtype.val h2
    have hroot₁ : α ≠ 0 ∧ ∃ u, Orbit4.pinning G₁E w₁' α u := by
      refine ⟨hαne, ?_⟩
      obtain ⟨A, hA_ne, hA_wt, hspan⟩ := FL.tangent_range_span hrm_back (PinLines.full (PinLines.geom hM₁) hrm_back)
      have hA_t : A ∈ FL.tangent (FL.posStream T₁ G₁E α) := by
        rw [hspan]; exact Submodule.subset_span (Set.mem_singleton A)
      exact ⟨A, (PinLines.pin_iff ht₁).mpr ⟨hA_ne, FL.tangent_mono (FL.posStream_le T₁ G₁E α) hA_t, hA_wt⟩⟩
    have htor₂_mem : ∀ t : Fin r → Eˣ, torUnit w₂ t ∈ G₂' := fun t => by
      obtain ⟨q, hq, hqe⟩ := hM₂.2.2.2.2.1 t; rwa [show torUnit w₂ t = q from Units.ext hqe.symm]
    exact (hM₁.2.2.2.2.2.2 α β).mpr ⟨hroot₁, hpair, (φ'.symm ⟨g₂, hg₂⟩).val, (φ'.symm ⟨g₂, hg₂⟩).2, fun t => by
      have h1 : (⟨g₂, hg₂⟩ : G₂') * ⟨torUnit w₂ t, htor₂_mem t⟩ * (⟨g₂, hg₂⟩ : G₂')⁻¹ =
          ⟨torUnit w₂ (fun i => t i / (∏ j, t j ^ α j) ^ β i), htor₂_mem _⟩ :=
        Subtype.ext (Units.ext (hg₂ref t))
      have h2 := congrArg φ'.symm h1
      simp only [map_mul, map_inv] at h2
      have hL : (φ'.symm ⟨g₂, hg₂⟩).val * torUnit w₁' t * ((φ'.symm ⟨g₂, hg₂⟩).val)⁻¹ =
          torUnit w₁' (fun i => t i / (∏ j, t j ^ α j) ^ β i) := by
        have hval := congrArg Subtype.val h2
        change (φ'.symm ⟨g₂, hg₂⟩).val * (φ'.symm ⟨torUnit w₂ t, htor₂_mem t⟩).val *
          ((φ'.symm ⟨g₂, hg₂⟩).val)⁻¹ = (φ'.symm ⟨torUnit w₂ _, htor₂_mem _⟩).val at hval
        rwa [hT_inv t ⟨torUnit w₂ t, htor₂_mem t⟩ rfl, hT_inv _ ⟨torUnit w₂ _, htor₂_mem _⟩ rfl] at hval
      exact congrArg Units.val hL⟩

end
end V4UMPA
