import Conjectures.LanglandsBridges.V4HyperspecialIntegralModelConjugacy.Adjoint

/- SPDX-License-Identifier: Apache-2.0
   Adapted from CGandGameEngineLearner/goldbach-proofs at 1afab96023d6a60b7079d34a9d438762916e1ce8.
   Extracted local dependencies of integral-model descent, omitting the conflicting
   global StandardLevi imports. Sources under Conjectures/LanglandsBridges/
   V4UnramifiedIntegralModelDescent.lean -/

open Filter Topology TMA ResearchSupport.Defs.Ramanujan EnvB ITw
namespace LFD
noncomputable section
open IsLocalRing

abbrev Frac {K L : Type} [Field K] [Field L] (w : PS K →+* L) : Subfield L :=
  Subfield.closure (Set.range w)

structure LocalData {K F : Type} [Field K] [Field F]
    (v : Place F) (V : ValuationSubring (B F)) (ι : K →+* B F) (p n : ℕ)
    [Fact p.Prime] [CharP K p] (g : G F) (w : PS K →+* E V) (τ : E V ≃+* E V) : Prop where
  sub : IntegralPS v V w
  base : liftK w = (coeV V).comp ι
  act : ∀ z, τ (w z) = w (PowerSeries.map (fr K p n) z)
  coe : ∀ z, τ (coeV V z) = coeV V (g z)
  fix : ∀ z, PowerSeries.map (fr K p n) z = z → w z ∈ ground (coeV V)
  card : Nat.card (ResidueField v.val) = p ^ n
  hq : 1 < p ^ n
  cont : Continuous τ
  uni : ∃ t : v.val, Irreducible t ∧ w PowerSeries.X = emb V t.val
  integral : ∀ x ∈ ground (coeV V), x ∈ O V → x ∈ w.range

variable {K F : Type} [Field K] [Field F] {v : Place F} {V : ValuationSubring (B F)}
  {ι : K →+* B F} {p n : ℕ} [Fact p.Prime] [CharP K p] {g : G F} {w : PS K →+* E V}
  {τ : E V ≃+* E V}
namespace LocalData
variable (h : LocalData v V ι p n g w τ)

include h

lemma ground_fix {x : E V} (hx : x ∈ ground (coeV V)) : τ x = x := by
  refine isClosed_eq h.cont continuous_id |>.closure_subset_iff.mpr ?_ hx
  rintro _ ⟨a,rfl⟩
  change τ (coeV V (algebraMap F (B F) a)) = _
  rw [h.coe,g.commutes]
  rfl

lemma base_le : ground (coeV V) ≤ Frac w := by
  intro x hx
  rcases (O V).mem_or_inv_mem x with hxv | hxv
  · exact Subfield.subset_closure (h.integral _ hx hxv)
  · have hsub : x⁻¹ ∈ Frac w := Subfield.subset_closure (h.integral _ (inv_mem hx) hxv)
    exact (inv_inv x) ▸ (show x⁻¹⁻¹ ∈ Frac w from inv_mem hsub)

lemma mem_range {x : E V} (hx : x ∈ Frac w) (ho : x ∈ O V) : x ∈ w.range := by
  change x ∈ Subfield.closure (w.range : Set (E V)) at hx
  rw [Subfield.mem_closure_iff,Subring.closure_eq] at hx
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := hx
  by_cases ha : w a = 0
  · rw [ha,zero_div]; exact zero_mem _
  by_cases hb : w b = 0
  · rw [hb,div_zero]; exact zero_mem _
  rcases ValuationRing.dvd_total b a with ⟨c,rfl⟩ | ⟨c,rfl⟩
  · rw [map_mul,mul_div_cancel_left₀ _ hb]
    exact ⟨c,rfl⟩
  · rw [map_mul,div_mul_eq_div_div,div_self ha,one_div] at ho ⊢
    have hu : IsUnit c := by
      rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
      intro ez
      obtain ⟨d,rfl⟩ := PowerSeries.X_dvd_iff.mpr ez
      have ne : w (PowerSeries.X*d) ≠ 0 :=
        right_ne_zero_of_mul (by rw [←map_mul]; exact hb)
      have lo : 1 ≤ Valued.v (w (PowerSeries.X*d)) := by
        change Valued.v (w (PowerSeries.X*d))⁻¹ ≤ 1 at ho
        rw [map_inv₀,inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero (Valued.v (R:=E V))).mpr ne))] at ho
        exact ho
      rw [map_mul,map_mul] at lo
      exact (not_lt_of_ge lo) ((mul_le_of_le_one_right zero_le
        (show Valued.v (w d) ≤ 1 from h.sub.mem d)).trans_lt h.sub.ini)
    obtain ⟨u,rfl⟩ := hu
    exact ⟨↑u⁻¹,by simp⟩

lemma frac_fixed {x : E V} (hx : x ∈ Frac w) (ht : τ x = x) : x ∈ ground (coeV V) := by
  have go (y : E V) (hy : y ∈ Frac w) (ho : y ∈ O V) (he : τ y = y) :
      y ∈ ground (coeV V) := by
    obtain ⟨z,rfl⟩ := h.mem_range hy ho
    rw [h.act] at he
    exact h.fix z (h.sub.inj he)
  rcases (O V).mem_or_inv_mem x with ho | ho
  · exact go x hx ho ht
  · simpa using inv_mem (go x⁻¹ (inv_mem hx) ho (by rw [map_inv₀,ht]))

lemma coeff_le [IsAlgClosed K] {d : ℕ} (hd : 0 < d) :
    Subfield.closure (Set.range (ground (coeV V)).subtype ∪
      {x : E V | x ^ (Nat.card (ResidueField v.val) ^ d) = x}) ≤ Frac w := by
  rw [Subfield.closure_le]
  rintro y (⟨x,rfl⟩|hy)
  · exact h.base_le x.property
  · have he : 1 < Nat.card (ResidueField v.val) ^ d := by
      rw [h.card]; exact one_lt_pow₀ h.hq hd.ne'
    obtain ⟨c,hc,_⟩ := algFixed (liftK w) he y hy
    exact Subfield.subset_closure ⟨PowerSeries.C c,hc⟩

lemma ol [IsAlgClosed K] {d : ℕ} (hd : 0 < d) {x : E V}
    (hx : x ∈ Subfield.closure (Set.range (ground (coeV V)).subtype ∪
      {x : E V | x ^ (Nat.card (ResidueField v.val) ^ d) = x})) (ho : x ∈ O V) :
    x ∈ w.range := h.mem_range (h.coeff_le hd hx) ho

lemma inv_act [IsAlgClosed K] (x : E V) (hx : x ∈ w.range) : τ.symm x ∈ w.range := by
  obtain ⟨a,rfl⟩ := hx
  choose c hc using fun i : ℕ =>
    IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff i a)
      (pow_pos (Fact.out : p.Prime).pos n)
  have eq : PowerSeries.map (fr K p n) (PowerSeries.mk c) = a := by
    ext i
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk]
    exact hc i
  exact ⟨PowerSeries.mk c,τ.injective (by rw [h.act,eq,RingEquiv.apply_symm_apply])⟩
end LocalData
section Extension
open UniformSpace

lemma inverseStable (hg : ∀ z ∈ V, g z ∈ V) : ∀ z ∈ V, g.symm z ∈ V := by
  intro z hz
  let P := minpoly F z
  let Y := {a : B F | a ∈ P.aroots (B F) ∧ a ∈ V}
  have yf : Y.Finite := (P.aroots (B F)).finite_toSet.subset (fun _ h => h.1)
  let : Finite Y := yf
  let f : Y → Y := fun x => ⟨g x.val,(by
    obtain ⟨hne,he⟩ := Polynomial.mem_aroots.mp x.property.1
    exact ⟨Polynomial.mem_aroots.mpr ⟨hne,by rw [Polynomial.aeval_algHom_apply,he,map_zero]⟩,
      hg _ x.property.2⟩)⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (g.injective (congrArg Subtype.val h))
  have zY : z ∈ Y := ⟨Polynomial.mem_aroots.mpr
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z),minpoly.aeval _ _⟩,hz⟩
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi ⟨z,zY⟩
  have ey : g y.val = z := congrArg Subtype.val hy
  rw [←ey,AlgEquiv.symm_apply_apply]
  exact y.property.2

lemma toComplete (hv : V.comap (algebraMap F (B F)) = v.val)
    (hg : ∀ z ∈ V, g z ∈ V) :
    ∃ τ : E V →+* E V, Continuous τ ∧ ∀ z, τ (coeV V z) = coeV V (g z) := by
  let j := WithVal.equiv V.valuation
  let f := (coeV V).comp (g.toRingHom.comp j.toRingHom)
  have : IsDiscreteValuationRing v.val := v.property
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have tend := genUniform v V hv t ht
  have cf : Continuous f := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero]
    rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at tend ⊢
    intro γ _
    obtain ⟨n,hn⟩ := (tend γ trivial).exists
    let a := algebraMap F (B F) (t.val ^ n)
    have an : a ≠ 0 := (map_ne_zero _).mpr (pow_ne_zero n (fun e => ht.ne_zero (Subtype.ext e)))
    have ea : coeV V a = emb V t.val ^ n := map_pow (emb V) _ _
    have he : ∀ᶠ x : WithVal V.valuation in 𝓝 0, x / j.symm a ∈ ov (WithVal V.valuation) := by
      have ct : Continuous (fun x : WithVal V.valuation => x / j.symm a) :=
        continuous_id.div_const _
      apply (ct.tendsto 0).eventually
      apply (Valued.isOpen_valuationSubring _).eventually_mem
      simp only [zero_div]
      exact zero_mem _
    filter_upwards [he] with x hx
    have hv' : j x / a ∈ V := by
      have h' : V.valuation (j (x / j.symm a)) ≤ 1 := hx
      rw [map_div₀,RingEquiv.apply_symm_apply,V.valuation_le_one_iff] at h'
      exact h'
    have hs : small (O V) (emb V t.val ^ n) (f x) := by
      refine ⟨_,(memO V _).mpr (hg _ hv'),?_⟩
      change coeV V (g (j x)) = _
      rw [←ea,←map_mul,show a * g (j x / a) = g (j x) from by
        rw [map_div₀,show g a = a from g.commutes _,mul_div_cancel₀ _ an]]
    exact lt_of_le_of_lt (small_le hs) hn
  exact ⟨Completion.extensionHom f cf,Completion.continuous_extension,fun z =>
    Completion.extensionHom_coe f cf (j.symm z)⟩

lemma equivComplete (hv : V.comap (algebraMap F (B F)) = v.val)
    (hg : ∀ z ∈ V, g z ∈ V) :
    ∃ τ : E V ≃+* E V, Continuous τ ∧ ∀ z, τ (coeV V z) = coeV V (g z) := by
  obtain ⟨a,ca,ha⟩ := toComplete hv hg
  obtain ⟨b,cb,hb⟩ := toComplete hv (inverseStable hg)
  have ab : a.comp b = RingHom.id _ := by
    ext z
    refine Completion.induction_on (p := fun z => a (b z) = z) z (isClosed_eq (ca.comp cb) continuous_id) ?_
    intro x
    change a (b (coeV V x.ofVal)) = coeV V x.ofVal
    rw [hb,ha,AlgEquiv.apply_symm_apply]
  have ba : b.comp a = RingHom.id _ := by
    ext z
    refine Completion.induction_on (p := fun z => b (a z) = z) z (isClosed_eq (cb.comp ca) continuous_id) ?_
    intro x
    change b (a (coeV V x.ofVal)) = coeV V x.ofVal
    rw [ha,hb,AlgEquiv.symm_apply_apply]
  exact ⟨RingEquiv.ofRingHom a b ab ba,ca,ha⟩
end Extension
section Make
lemma construct [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p]
    (hk : finiteOver K p) (ι : K →+* B F)
    [Finite (ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val) :
    ∃ (n : ℕ) (g : G F) (w : PS K →+* E V) (τ : E V ≃+* E V),
      LocalData v V ι p n g w τ := by
  have : CharP (E V) p :=
    CharP.of_ringHom_of_ne_zero (emb V) p (Fact.out : p.Prime).ne_zero
  have : ExpChar (O V) p := (O V).subtype.expChar (fun x y e => Subtype.ext e) p
  have : IsDiscreteValuationRing v.val := v.property
  obtain ⟨n,g,card,q,hg,hc⟩ := localFrob p hk ι hv
  obtain ⟨τ,ct,co⟩ := equivComplete hv hg
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have ht0 : t.val ≠ 0 := fun e => ht.ne_zero (Subtype.ext e)
  have tend := genUniform v V hv t ht
  obtain ⟨w,base,wx,wm⟩ := getEv ((coeV V).comp ι)
    (fun z => (memO V _).mpr (cMem hk ι V z)) ((TMA.memV v V hv _).mpr t.property) tend
  have tw : Tendsto (fun k : ℕ => w PowerSeries.X ^ k) atTop (𝓝 0) := by
    rw [wx]
    exact tend
  obtain ⟨sub,fix⟩ := basicExpansion hv ht wx wm tend card q
  refine ⟨n,g,w,τ,sub,base,?_,co,fix,card,q,ct,⟨t,ht,wx⟩,?_⟩
  · intro z
    have eq : τ ∘ part (liftK w) (w PowerSeries.X) z =
        part (liftK w) (w PowerSeries.X) (PowerSeries.map (fr K p n) z) := by
      funext r
      have e : τ (w PowerSeries.X) = w PowerSeries.X := by
        rw [wx,emb,RingHom.comp_apply,co,g.commutes]
      simp only [Function.comp_apply,part,map_sum,map_mul,map_pow,e,base,
        RingHom.comp_apply,co,hc,PowerSeries.coeff_map,fr,iterateFrobenius_def]
    have ty := (ct.tendsto _).comp (limitPart tw z (tailP wm z))
    rw [eq] at ty
    exact tendsto_nhds_unique ty (limitPart tw _ (tailP wm _))
  · intro x hx xo
    let A := {z : E V | z ∈ O V ∧ z ∈ ground (coeV V)}
    refine psDigits wm tw A (fun _ hz => hz.1) ?_ x ⟨xo,hx⟩
    intro y hy
    let j := wloc v V hv
    let k := (liftK w).codRestrict (O V) (fun a => wm _)
    obtain ⟨b,hb⟩ := nearEmb hv hy.1 hy.2 t ht.ne_zero
    obtain ⟨c,cc,ec⟩ := nextDig ht j (wlocN hv ht) card q k b
    have eq := hb.add ec
    rw [sub_add_sub_cancel] at eq
    obtain ⟨r,hr,er⟩ := eq
    have es : y - liftK w c = w PowerSeries.X * r := by rw [wx]; exact er
    have wc : liftK w c ∈ ground (coeV V) := fix (PowerSeries.C c)
      (by rw [PowerSeries.map_C,show fr K p n c = c from cc])
    have nz : w PowerSeries.X ≠ 0 := by rw [wx]; exact (map_ne_zero _).mpr ht0
    have rg : r ∈ ground (coeV V) := by
      rw [←mul_div_cancel_left₀ r nz,←es]
      exact div_mem (sub_mem hy.2 wc) (wx ▸ memEmb V t.val)
    exact ⟨c,r,⟨hr,rg⟩,sub_eq_iff_eq_add'.mp es⟩
end Make
namespace LocalData
section Entry
variable {I : Type} [Fintype I] [DecidableEq I] {σ : G F →* Equiv.Perm I}

lemma fixedEntry (x : M I (B F)) (hx : fixM (splitD F I) σ x)
    (a : G F) (i j : I) : a (x i j) = x (σ a i) (σ a j) := by
  have e : tw (splitD F I) σ a x = x := hx.2 a
  rw [spEq] at e
  have q := congrArg (fun z : M I (B F) => z (σ a i) (σ a j)) e
  simpa only [Matrix.of_apply,Equiv.symm_apply_apply] using q

lemma entry_mem (h : LocalData v V ι p n g w τ) [IsAlgClosed K] [CharP F p]
    [Finite (ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val)
    (hi : ∀ a ∈ V.inertiaSubgroup F, σ a.val = 1) (x : M I (B F))
    (hx : fixM (splitD F I) σ x) (i j : I) :
    coeV V (x i j) ∈ Frac w := by
  let S := Set.range (fun k : I × I => x k.1 k.2)
  let L := IntermediateField.adjoin F S
  have fs : Finite S := Set.finite_range _
  have fd : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    fun _ _ => Algebra.IsIntegral.isIntegral _
  have sep : Algebra.IsSeparable F L := by
    apply (IntermediateField.isSeparable_adjoin_iff_isSeparable F (B F)).mpr
    rintro _ ⟨k,rfl⟩
    exact hx.1 k.1 k.2
  have mem (r s : I) : x r s ∈ L := IntermediateField.subset_adjoin F S ⟨(r,s),rfl⟩
  have norm : Normal F L := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    rintro a _ ⟨z,hz,rfl⟩
    change a z ∈ L
    induction hz using IntermediateField.adjoin_induction F with
    | mem _ he =>
      obtain ⟨k,rfl⟩ := he
      rw [fixedEntry x hx]
      exact mem _ _
    | algebraMap y => rw [a.commutes];exact L.algebraMap_mem _
    | add _ _ _ _ ha hb => rw [map_add];exact add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul];exact mul_mem ha hb
    | inv _ _ ha => rw [map_inv₀];exact inv_mem ha
  have gal : IsGalois F L := IsGalois.mk
  have inertia (a) (ha : a ∈ V.inertiaSubgroup F) (z) (hz : z ∈ L) : a.val z = z := by
    induction hz using IntermediateField.adjoin_induction F with
    | mem _ he =>
      obtain ⟨k,rfl⟩ := he
      rw [fixedEntry x hx,hi a ha]
      rfl
    | algebraMap y => rw [a.val.commutes]
    | add _ _ _ _ ha hb => rw [map_add,ha,hb]
    | mul _ _ _ _ ha hb => rw [map_mul,ha,hb]
    | inv _ _ ha => rw [map_inv₀,ha]
  obtain ⟨d,hd,hm⟩ := TMA.denom v V hv (x i j)
  have ne : emb V d.val ≠ 0 := (map_ne_zero _).mpr (fun e => hd (Subtype.ext e))
  have hu := TwistJ.inertUnram p hv inertia (L.mul_mem (L.algebraMap_mem d.val) (mem i j)) hm w h.sub
  have hs : emb V d.val * coeV V (x i j) ∈ Frac w := by
    rw [emb,RingHom.comp_apply,←map_mul]
    exact Subfield.subset_closure hu
  rw [←mul_div_cancel_left₀ (coeV V (x i j)) ne]
  exact div_mem hs (h.base_le (memEmb V d.val))

omit [Fintype I] [DecidableEq I] in
lemma coefficients {D : Type} [Field D] (A : Subfield D) {J : Type} [Fintype J]
    {b : J → M I D} {u : J → D} (li : LinearIndependent D b)
    (hb : ∀ t i j, b t i j ∈ A) (hu : ∀ i j, lin b u i j ∈ A) : ∀ t, u t ∈ A := by
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap A D)
    (LinearMap.ker_eq_bot.mpr (algebraMap A D).injective)
  let r := (Algebra.linearMap A D).comp q
  have re (x : D) (hx : x ∈ A) : r x = x :=
    congrArg (Algebra.linearMap A D) (LinearMap.congr_fun hq ⟨x,hx⟩)
  have eq : lin b (r ∘ u) = lin b u := by
    ext i j
    conv_rhs => rw [←re _ (hu i j)]
    simp only [lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,Function.comp_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm,mul_comm (u t)]
    exact (r.map_smul (⟨_,hb t i j⟩ : A) (u t)).symm
  intro t
  have e : r (u t) = u t := Fintype.linearIndependent_iffₛ.mp li _ _ eq t
  rw [←e]
  exact (q (u t)).property
end Entry
end LocalData
namespace LocalData
section Criterion
variable {I : Type} [Fintype I] [DecidableEq I] {σ : G F →* Equiv.Perm I}
    {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I (B F))}

lemma fixed_iff (h : LocalData v V ι p n g w τ) [IsAlgClosed K] [CharP F p]
    [Finite (ResidueField v.val)] (hv : V.comap (algebraMap F (B F)) = v.val)
    (ho : IsOpen (σ.ker : Set (G F))) (hg : ∀ x, x ∈ H ↔ ICv.good S x)
    (hs : stable H σ) (hi : ∀ a ∈ V.inertiaSubgroup F, σ a.val = 1)
    (x : U I (E V)) (hx : ICv.good S x) :
    x.val ∈ Loc (splitD F I) σ (coeV V) ↔
      (∀ i j, x.val i j ∈ Frac w) ∧ sh (σ g) τ.toRingHom x = x := by
  obtain ⟨b,hb⟩ := getFrame p ho hg hs (d:=splitD F I) (IsLocallyConstant.const _)
    (fun _ => H.one_mem) (splitS H σ) (splitM H σ)
  let C := (coeV V).mapMatrix ∘ b
  have cm (t i j) : C t i j ∈ Frac w := h.entry_mem hv hi _ (hb.fix t) i j
  obtain ⟨u,eq,unique⟩ := hb.unique hg (coeV V) x hx
  have shift (t i j) : τ (C t ((σ g).symm i) ((σ g).symm j)) = C t i j := by
    change τ (coeV V (b t _ _)) = coeV V (b t i j)
    rw [h.coe,fixedEntry _ (hb.fix t),Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have shx : (sh (σ g) τ.toRingHom x).val = lin C (τ ∘ u) := by
    ext i j
    rw [sh_val,eq]
    change τ (lin C u _ _) = _
    simp only [lin,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,shift,
      Function.comp_apply]
  constructor
  · intro hloc
    rw [eq,hb.localLin] at hloc
    have tu : τ ∘ u = u := funext fun j => h.ground_fix (hloc j)
    constructor
    · intro i j
      rw [eq,lin,Matrix.sum_apply]
      exact sum_mem fun t _ => mul_mem (h.base_le (hloc t)) (cm t i j)
    apply Units.ext
    rw [shx,tu]
    exact eq.symm
  rintro ⟨hm,e⟩
  rw [e] at shx
  have tu : τ ∘ u = u := unique _ shx
  rw [eq,hb.localLin]
  rw [eq] at hm
  exact fun t => h.frac_fixed (coefficients (Frac w) (hb.li (coeV V)) cm hm t)
    (congrFun tu t)
end Criterion
end LocalData

end
end LFD

open Filter Topology TMA ResearchSupport.Defs.Ramanujan EnvB ITw
namespace DescJ
noncomputable section
open MvPolynomial

section Moments
variable {K F L Γ T I : Type} [Field K] [Field F] [Algebra F K] [Field L]
  [LinearOrderedCommGroupWithZero Γ] [Valued L Γ] [Algebra K L] [Fintype T] [DecidableEq T]
  [Fintype I]

lemma extend_zero (a b : I → L)
    (h : ∀ l : L →ₗ[K] K, ∑ i, algebraMap K L (l (a i)) * b i = 0) :
    ∑ i, a i * b i = 0 := by
  classical
  let W := Submodule.span K (Set.range a)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range a)
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let e := Module.finBasis K W
  let l := fun j => (e.coord j).comp p
  have ha (i : I) : ∑ j, (e j).val * algebraMap K L (l j (a i)) = a i := by
    let x : W := ⟨a i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hx : p (a i) = x := LinearMap.congr_fun hp x
    have he := congrArg W.subtype (e.sum_repr (p (a i)))
    rw [hx,map_sum] at he
    change _ = a i at he
    apply Eq.trans _ he
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,Algebra.smul_def,mul_comm]
    change algebraMap K L (e.repr (p (a i)) j) * (e j).val = _
    rw [hx]
    rfl
  calc
    _ = ∑ i, (∑ j, (e j).val * algebraMap K L (l j (a i))) * b i := by simp_rw [ha]
    _ = ∑ j, (e j).val * ∑ i, algebraMap K L (l j (a i)) * b i := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [h]

def mon (R : Type) [CommRing R] (d : T →₀ ℕ) (x : T → R) := ∏ i, x i ^ d i

lemma small_pair (W : ValuationSubring L) (t x y x' y' : L)
    (hx : x ∈ W) (hy : y' ∈ W)
    (ha : small W t (x-x')) (hb : small W t (y-y')) :
    small W t (x*y - x'*y') := by
  rw [show x*y-x'*y' = x*(y-y')+y'*(x-x') by ring]
  exact (hb.scale hx).add (ha.scale hy)

lemma small_mon (W : ValuationSubring L) (t : L) (x y : T → L)
    (hx : ∀ i, x i ∈ W) (hy : ∀ i, y i ∈ W)
    (h : ∀ i, small W t (x i - y i)) (d : T →₀ ℕ) :
    small W t (mon L d x - mon L d y) := by
  have hp (i : T) (n : ℕ) : small W t (x i ^ n - y i ^ n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,sub_self];exact small.zero _ _
    | succ n ih =>
      rw [pow_succ,pow_succ]
      exact small_pair _ _ _ _ _ _ (pow_mem (hx i) n) (hy i) ih (h i)
  unfold mon
  induction (Finset.univ : Finset T) using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty,sub_self];exact small.zero _ _
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact small_pair _ _ _ _ _ _ (pow_mem (hx i) _) (prod_mem fun j _ => pow_mem (hy j) _) (hp i _) ih

def formM (d : I → T →₀ ℕ) (a : I → K) : MvPolynomial T K :=
  ∑ i, C (a i) * mon (MvPolynomial T K) (d i) X

omit [DecidableEq T] in
lemma eval_formM (d : I → T →₀ ℕ) (a : I → K) (x : T → L) :
    aeval x (formM d a) = ∑ i, algebraMap K L (a i) * mon L (d i) x := by
  simp only [formM,mon,map_sum,map_mul,aeval_C,map_prod,map_pow,aeval_X]

omit [DecidableEq T] in
lemma jet_formM (d : I → T →₀ ℕ) (a : I → K) (x y : T → K)
    (P : T → MvPolynomial T K) (k : ℕ) :
    (arc x y (aeval P (formM d a))).coeff k =
    ∑ i, a i * (mon (Polynomial K) (d i) (fun j => arc x y (P j))).coeff k := by
  simp only [formM,mon,arc,map_sum,map_mul,map_prod,map_pow,aeval_X,aeval_C,
    AlgHom.commutes,Polynomial.finsetSum_coeff, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]

/- Extend the small-arc argument of EnvB.spans from linear coordinates
to a finite list of monomials with coefficients in a larger field. -/
lemma arc_vanish [Infinite F] [CompleteSpace L] {Y : Set (T → K)} [(vanI Y).IsPrime]
    (V : Submodule F (T → K)) (hV : Submodule.span K (V : Set (T → K)) = ⊤)
    (x : T → K) (hx : x ∈ V) (hy : x ∈ Y) (hr : ∀ i, x i ∈ wRing L)
    {P : T → R T K} (hp : Retr (vanI Y) P) (pv : ∀ z ∈ V, stepP P z ∈ V)
    (u : F) (hu : u ≠ 0) (ht : Tendsto
      (fun n : ℕ => algebraMap K L (algebraMap F K u)^n) atTop (𝓝 0))
    (d : I → T →₀ ℕ) (a : I → L)
    (hsat : ∀ w : T → L, (∀ f ∈ vanI Y, aeval w f = 0) →
      w ∈ closure (incT K L '' (V : Set (T → K))) →
        ∑ i, a i * mon L (d i) w = 0)
    (l : L →ₗ[K] K) : formM d (l ∘ a) ∈ vanI Y := by
  classical
  apply jetVan V hV x hx hy hp
  intro n y hv k hk
  let m := 2*n
  let q := fun i => arc x y (itP P m i)
  let Q := fun i => mon (Polynomial K) (d i) q
  let W := {z : I → L | ∑ i, a i * z i = 0}
  have hc : IsClosed W := isClosed_eq (by fun_prop) continuous_const
  let s := fun j : ℕ => algebraMap F K (u^j)
  let t := fun j => algebraMap K L (s j)
  have nt (j) : t j ≠ 0 := by simp [t,s,hu]
  have ht' : Tendsto t atTop (𝓝 0) := by simpa only [t,s,map_pow] using ht
  have hpw : ∀ᶠ j in atTop, Tendsto (fun i : ℕ => t j ^ (i+1)) atTop (𝓝 0) := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have he : Tendsto (fun i : ℕ => j*(i+1)) atTop atTop :=
      tendsto_atTop_mono (f:=id) (fun i => by
        change i ≤ j * (i+1)
        exact le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_left _ hj)) tendsto_id
    simpa only [t,s,map_pow, Function.comp_def,pow_mul] using ht.comp he
  have stab (j) : ∀ z ∈ W, ∀ z' ∈ W, ((t j)^2)⁻¹ • (z-z') ∈ W := by
    intro z hz z' hz'
    change ∑ i, a i * z i = 0 at hz
    change ∑ i, a i * z' i = 0 at hz'
    change ∑ i, a i * _ = 0
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_left_comm (a _) ((t j)^2)⁻¹,
      ←Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,hz,hz',sub_zero,mul_zero]
  let z := fun j i => (q i).eval₂ (algebraMap K L) (t j ^ 2)
  have zi (i : T) : ∀ᶠ j in atTop, z j i ∈ ov L := by
    have hz : Tendsto (fun j => z j i) atTop (𝓝 (algebraMap K L (x i))) := by
      have he : (q i).eval₂ (algebraMap K L) 0 = algebraMap K L (x i) := by
        have h : (q i).eval 0 = x i := by
          have e := congrFun (arcIt x y 0 P m) i
          rw [zero_smul,add_zero] at e
          change (q i).eval 0 = (stepP P)^[m] x i at e
          rw [Function.iterate_fixed (itFix hp x hy)] at e
          exact e
        rw [←h,←Polynomial.eval₂_at_apply,map_zero]
      rw [←he]
      apply ((q i).continuous_eval₂ _).continuousAt.tendsto.comp
      simpa using ht'.pow 2
    exact hz.eventually ((Valued.isOpen_valuationSubring L).mem_nhds (hr i))
  have tz : ∀ᶠ j in atTop, t j ∈ ov L :=
    ht'.eventually ((Valued.isOpen_valuationSubring L).mem_nhds (zero_mem _))
  have ha : ∀ᶠ j in atTop, ∃ w ∈ W, ∀ i, small (ov L) ((t j)^(m+1))
      (w i - (Q i).eval₂ (algebraMap K L) ((t j)^2)) := by
    filter_upwards [solve hy hr hp y (u:=s) ht' hpw,eventually_all.mpr zi,tz] with j hj hz htj
    obtain ⟨w,hw,hw',hclose⟩ := hj
    have hloc : w ∈ closure (incT K L '' (V : Set (T → K))) := by
      apply mem_closure_of_tendsto hw'
      filter_upwards with b
      exact ⟨_,by
        rw [show (s j)^2 = algebraMap F K ((u^j)^2) from (map_pow ..).symm]
        exact trajMem V P pv hx hv _ _,rfl⟩
    have he (i) : small (ov L) (t j ^ (m+1)) (w i - z j i) := by
      unfold z t
      rw [←map_pow (algebraMap K L) (s j) 2,Polynomial.eval₂_at_apply]
      have e : (q i).eval (s j ^ 2) = traj P (x + s j ^ 2 • y) m i :=
        congrFun (arcIt x y (s j ^ 2) P m) i
      rw [e]
      exact hclose m i
    have hwm (i) : w i ∈ ov L := by
      have h := add_mem ((he i).mem (pow_mem htj _)) (hz i)
      rwa [sub_add_cancel] at h
    refine ⟨fun i => mon L (d i) w,hsat w hw hloc,?_⟩
    intro i
    have eq : (Q i).eval₂ (algebraMap K L) ((t j)^2) = mon L (d i) (z j) := by
      change (Polynomial.eval₂RingHom (algebraMap K L) ((t j)^2)) (Q i) = _
      unfold Q mon
      rw [map_prod]
      exact Finset.prod_congr rfl (fun u _ => map_pow _ _ _)
    rw [eq]
    exact small_mon _ _ _ _ hwm hz he _
  have hn : ∑ i, a i * algebraMap K L ((Q i).coeff k) = 0 :=
    readC W hc nt ht' stab Q m ha k (by unfold m;omega)
  have ee := congrArg l hn
  rw [map_sum,map_zero] at ee
  rw [jet_formM]
  refine Eq.trans (Finset.sum_congr rfl ?_) ee
  intro i _
  change l (a i) * (Q i).coeff k = _
  rw [mul_comm (a i),←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

end Moments

section Density
variable {F I L : Type} [Fintype I] [DecidableEq I] [Field F] [Field L]

def Dense (H P : Subgroup (U I L)) : Prop :=
  ∀ f : MvPolynomial (Z I) L, (∀ x ∈ H, eval (ICv.coord x) f = 0) →
    ∀ x ∈ P, eval (ICv.coord x) f = 0

lemma Dense.conj {H P : Subgroup (U I L)} (h : Dense H P) {a : U I L} (ha : a ∈ P)
    (f : MvPolynomial (Z I) L) (hf : ∀ x ∈ H, eval (ICv.coord (a*x*a⁻¹)) f = 0) :
    ∀ x ∈ P, eval (ICv.coord x) f = 0 := by
  let e : L →+* MvPolynomial (Z I) L := C
  let c : Z I → MvPolynomial (Z I) L := fun i =>
    if i.1 then (a.val.map e * mat (X : Z I → MvPolynomial (Z I) L) true * a.inv.map e) i.2.1 i.2.2
    else (a.val.map e * (mat (X : Z I → MvPolynomial (Z I) L) false * a.inv.map e)) i.2.1 i.2.2
  have ec (x : U I L) : (fun i => aeval (ICv.coord x) (c i)) = ICv.coord (a*x*a⁻¹) := by
    funext ⟨b,i,j⟩
    cases b <;> simp [c,e,mat,ICv.coord,Matrix.mul_apply,map_sum]
  have he (x : U I L) : eval (ICv.coord x) (aeval c f) = eval (ICv.coord (a*x*a⁻¹)) f := by
    rw [←aeval_eq_eval,asub,ec,aeval_eq_eval]
  intro x hx
  have ht := h (aeval c f) (fun y hy => (he y).trans (hf _ hy)) (a⁻¹*x*a)
    (P.mul_mem (P.mul_mem (P.inv_mem ha) hx) ha)
  rw [he] at ht
  simpa [mul_assoc] using ht

lemma rational_dense [Infinite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {G' : Subgroup (U I (B F))} {σ : G F →* Equiv.Perm I} {S : Set (MvPolynomial (Z I) ℤ)}
    {v : Place F} {V : ValuationSubring (B F)}
    {H P : Subgroup (U I (E V))}
    [(vanI (pts G')).IsPrime] (ho : IsOpen (σ.ker : Set (G F)))
    (hg : ∀ x, x ∈ G' ↔ ICv.good S x) (hs : stable G' σ)
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ Loc (splitD F I) σ (coeV V))
    (hP : ∀ x, x ∈ P ↔ ICv.good S x) : Dense H P := by
  classical
  let : Algebra (B F) (E V) := (coeV V).toAlgebra
  obtain ⟨u,hu,_,ht⟩ := uniform v V hv
  obtain ⟨P₀,hp,pv⟩ := descendedRet p ho hg hs
  intro f hf z hz
  let d := fun i : ↥f.support => i.val
  let a := fun i : ↥f.support => f.coeff i.val
  have evalf (w : Z I → E V) : eval w f = ∑ i, a i * mon (E V) (d i) w := by
    rw [MvPolynomial.eval_eq']
    exact (Finset.sum_attach f.support (fun t => f.coeff t * ∏ j, w j ^ t j)).symm
  have hsat (w : Z I → E V) (hw : ∀ q ∈ vanI (pts G'), aeval w q = 0)
      (he : w ∈ closure (incT (B F) (E V) '' (space (rot σ) : Set (Z I → B F)))) :
      ∑ i, a i * mon (E V) (d i) w = 0 := by
    obtain ⟨y,hy,rfl⟩ := isPoint hg w hw
    rw [←evalf]
    exact hf y ((hH y).mpr ⟨hy,inSplit _ he⟩)
  have yy : ICv.coord (1 : U I (B F)) ∈ pts G' := ⟨1,G'.one_mem,rfl⟩
  rw [evalf]
  apply extend_zero (K:=B F)
  intro l
  have h := arc_vanish (space (rot σ)) (fixedSpan p ho) _ (idFix σ) yy (idInt (wRing (E V)))
    hp pv u hu ht d a hsat l
  exact (eval_formM d (l ∘ a) (ICv.coord z)).symm.trans (vanK hg z ((hP _).mp hz) _ h)

end Density

section Span
variable {I L : Type} [Fintype I] [DecidableEq I] [Field L]
    {H P : Subgroup (U I L)} {D : Subfield L}

lemma Dense.linear (h : Dense H P) (x : U I L) (hx : x ∈ P) :
    x.val ∈ Submodule.span L (Set.range fun y : H => y.val.val) := by
  classical
  by_contra hm
  obtain ⟨l,hl,hkill⟩ := Submodule.exists_le_ker_of_notMem hm
  let m : (Z I → L) →ₗ[L] L :=
    { toFun := fun z => l (mat z true)
      map_add' := fun a b => l.map_add (mat a true) (mat b true)
      map_smul' := fun c a => l.map_smul c (mat a true) }
  have he (z : U I L) : eval (ICv.coord z) (linPol m) = l z.val := by
    rw [←aeval_eq_eval,linPolEval]
    rfl
  have hz : ∀ y ∈ H, eval (ICv.coord y) (linPol m) = 0 := by
    intro y hy
    rw [he]
    exact hkill (Submodule.subset_span (Set.mem_range_self (⟨y,hy⟩ : H)))
  exact hl ((he x).symm.trans (h _ hz x hx))

def rationalSpan (H : Subgroup (U I L)) (D : Subfield L) :=
  Submodule.span D (Set.range fun y : H => y.val.val)

lemma coordinates (hi : ∀ x ∈ H, ∀ i j, x.val i j ∈ D)
    {x : M I L} (hx : x ∈ rationalSpan H D) : ∀ i j, x i j ∈ D := by
  unfold rationalSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    exact hi y.val y.property
  | zero => exact fun _ _ => zero_mem _
  | add _ _ _ _ h k => exact fun i j => add_mem (h i j) (k i j)
  | smul c _ _ h => exact fun i j => D.mul_mem c.property (h i j)

lemma projectSpan (h : Dense H P) (hi : ∀ x ∈ H, ∀ i j, x.val i j ∈ D)
    (x : U I L) (hx : x ∈ P) (hx' : ∀ i j, x.val i j ∈ D) :
    x.val ∈ rationalSpan H D := by
  classical
  obtain ⟨p,hp⟩ := (Algebra.linearMap D L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap D L).injective)
  let pr (c : L) (z : M I L) : M I L := Matrix.of fun i j => (p (c * z i j)).val
  have pe (z : M I L) (hz : ∀ i j, z i j ∈ D) (c : L) : pr c z = p c • z := by
    ext i j
    let a : D := ⟨_,hz i j⟩
    have e : p (c * z i j) = a * p c := by
      rw [mul_comm]
      exact p.map_smul a c
    change (p (c*z i j)).val = (p c).val * z i j
    rw [e,mul_comm]
    rfl
  have proj (z : M I L) (hz : z ∈ Submodule.span L (Set.range fun y : H => y.val.val)) :
      ∀ c, pr c z ∈ rationalSpan H D := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y,rfl⟩ := hz
      intro c
      rw [pe _ (hi _ y.property)]
      exact (rationalSpan H D).smul_mem _ (Submodule.subset_span (Set.mem_range_self y))
    | zero =>
      intro c
      rw [pe (0 : M I L) (fun _ _ => zero_mem _),smul_zero]
      exact (rationalSpan H D).zero_mem
    | add z y _ _ hz hy =>
      intro c
      have he : pr c (z+y) = pr c z + pr c y := by
        ext i j
        simp [pr,mul_add]
      rw [he]
      exact (rationalSpan H D).add_mem (hz c) (hy c)
    | smul a z _ hz =>
      intro c
      have he : pr c (a • z) = pr (c*a) z := by
        ext i j
        simp [pr,mul_assoc]
      rw [he]
      exact hz _
  have hm := proj x.val (h.linear x hx) 1
  rw [pe _ hx',show p 1 = 1 from LinearMap.congr_fun hp (1:D),one_smul] at hm
  exact hm

lemma finite_span (hi : ∀ x ∈ H, ∀ i j, x.val i j ∈ D) :
    FiniteDimensional D (rationalSpan H D) := by
  classical
  obtain ⟨p,hp⟩ := (Algebra.linearMap D L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap D L).injective)
  let f : rationalSpan H D →ₗ[D] M I D :=
    { toFun := fun x => Matrix.of fun i j => p (x.val i j)
      map_add' := by intro x y; apply Matrix.ext; intro i j; exact p.map_add (x.val i j) (y.val i j)
      map_smul' := by intro a x; apply Matrix.ext; intro i j; exact p.map_smul a (x.val i j) }
  apply FiniteDimensional.of_injective f
  intro x y h
  apply Subtype.ext
  ext i j
  let a : D := ⟨_,coordinates hi x.property i j⟩
  let b : D := ⟨_,coordinates hi y.property i j⟩
  have e : a = b := (LinearMap.congr_fun hp a).symm.trans
    ((congrArg (fun m : M I D => m i j) h).trans (LinearMap.congr_fun hp b))
  exact congrArg (fun c : D => c.val) e

lemma Dense.adRev (h : Dense H P) {a : U I L} (ha : a ∈ P) (hx : H ≤ P)
    (hi : ∀ x ∈ H, ∀ i j, x.val i j ∈ D) (hy : ∀ x ∈ H, ∀ i j, (a*x*a⁻¹).val i j ∈ D)
    (x : U I L) (hp : x ∈ P) (hd : ∀ i j, x.val i j ∈ D) :
    (∀ i j, (a*x*a⁻¹).val i j ∈ D) ∧ (∀ i j, (a⁻¹*x*a).val i j ∈ D) := by
  classical
  let W := rationalSpan H D
  have : FiniteDimensional D W := finite_span hi
  let f : M I L →ₗ[D] M I L :=
    { toFun := fun y => a.val * y * a.inv
      map_add' := by intros; rw [mul_add,add_mul]
      map_smul' := by intro c y; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  let g : M I L → M I L := fun y => a.inv * y * a.val
  have gf (y : M I L) : g (f y) = y := by
    change a.inv * (a.val * y * a.inv) * a.val = _
    rw [←mul_assoc,←mul_assoc,a.inv_val,one_mul,mul_assoc,a.inv_val,mul_one]
  have hm : W ≤ W.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact projectSpan h hi (a * y.val * a⁻¹)
      (P.mul_mem (P.mul_mem ha (hx y.property)) (P.inv_mem ha)) (hy _ y.property)
  let q : W →ₗ[D] W := (f.comp W.subtype).codRestrict W fun z => hm z.property
  have hq : Function.Injective q := by
    intro y z e
    apply Subtype.ext
    exact (show Function.LeftInverse g f from gf).injective (congrArg (fun y : W => y.val) e)
  have hq' := (LinearMap.injective_iff_surjective (f:=q)).mp hq
  have mx := projectSpan h hi x hp hd
  obtain ⟨y,he⟩ := hq' ⟨x.val,mx⟩
  have eq : f y.val = x.val := congrArg (fun y : W => y.val) he
  have hgy : g x.val = y.val := (congrArg g eq.symm).trans (gf y.val)
  exact ⟨coordinates hi (show f x.val ∈ W from hm mx),
    coordinates hi (show g x.val ∈ W by rw [hgy];exact y.property)⟩

end Span

section Shift
variable {I L R T : Type} [Fintype I] [DecidableEq I] [Field L] [CommRing R]
    {H P : Subgroup (U I L)}

def conPoly (a : U I L) (j : Z I) : MvPolynomial (Z I) L :=
  ∑ k : I, (∑ i : I, C (a.val j.2.1 i) * X (j.1,i,k)) * C (a.inv k j.2.2)

lemma evalCon (a x : U I L) (j : Z I) :
    eval (ICv.coord x) (conPoly a j) = ICv.coord (a*x*a⁻¹) j := by
  rcases j with ⟨b,i,j⟩
  have e : (a*x*a⁻¹).inv = a.val * x.inv * a.inv := by
    change ((a*x*a⁻¹)⁻¹).val = _
    rw [mul_inv_rev,mul_inv_rev,inv_inv,←mul_assoc]
    rfl
  have e' : (a*x*a⁻¹).val = a.val*x.val*a.inv := rfl
  cases b <;> simp only [conPoly, map_sum, map_mul, eval_C, eval_X, ICv.coord,
    Bool.false_eq_true, ite_false, ite_true, e, e', Matrix.mul_apply]

lemma evalSubst {T' : Type} (x : T' → L) (u : T → MvPolynomial T' L) (f : MvPolynomial T L) :
    eval x (bind₁ u f) = eval (fun i => eval x (u i)) f :=
  eval₂Hom_bind₁ (RingHom.id L) x u f

lemma evalIn (W : Subring L) (i : R →+* L) (hi : ∀ r, i r ∈ W)
    (x : T → L) (hx : ∀ j, x j ∈ W) (f : MvPolynomial T R) :
    eval₂ i x f ∈ W := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact hi _
  | add p q hp hq => rw [eval₂_add]; exact W.add_mem hp hq
  | mul_X p j hp => rw [eval₂_mul,eval₂_X]; exact W.mul_mem hp (hx _)

lemma Dense.bridge (hd : Dense H P) (W : Subring L)
    (i k : R →+* L) (hi : ∀ t, i t ∈ W) (hk : ∀ t, k t ∈ W)
    (z : H → T → L) (a b : U I L) (ha : a ∈ P)
    (f : Z I → MvPolynomial T R) (h : T → MvPolynomial (Z I) R)
    (hf : ∀ x : H, ∀ j, ICv.coord (b*x.val*b⁻¹) j = eval₂ i (z x) (f j))
    (hh : ∀ x : H, ∀ j, z x j = eval₂ k (ICv.coord (a*x.val*a⁻¹)) (h j))
    (y : U I L) (hy : y ∈ P) (hyW : ∀ j, ICv.coord y j ∈ W) :
    ∀ j, ICv.coord ((b*a⁻¹)*y*(b*a⁻¹)⁻¹) j ∈ W := by
  intro j
  let F := conPoly (b*a⁻¹) j - bind₁ (fun t => MvPolynomial.map k (h t))
    (MvPolynomial.map i (f j))
  have key (u : U I L) : eval (ICv.coord u) F =
      ICv.coord ((b*a⁻¹)*u*(b*a⁻¹)⁻¹) j -
        eval₂ i (fun t => eval₂ k (ICv.coord u) (h t)) (f j) := by
    simp only [F,map_sub,evalCon,evalSubst,eval₂_eq_eval_map]
  have hF : ∀ x ∈ H, eval (ICv.coord (a*x*a⁻¹)) F = 0 := by
    intro x hx
    rw [key,sub_eq_zero,show (b*a⁻¹)*(a*x*a⁻¹)*(b*a⁻¹)⁻¹ = b*x*b⁻¹ by group]
    have hm := hf ⟨x,hx⟩ j
    rw [funext (hh ⟨x,hx⟩)] at hm
    exact hm
  have hv := hd.conj ha _ hF y hy
  rw [key,sub_eq_zero] at hv
  rw [hv]
  exact evalIn W i hi _ (fun _ => evalIn W k hk _ hyW _) _

def shZ (ρ : Equiv.Perm I) (j : Z I) : Z I := (j.1,ρ j.2.1,ρ j.2.2)

lemma coordSh (ρ : Equiv.Perm I) (τ : L ≃+* L) (u : U I L) (j : Z I) :
    ICv.coord (sh ρ τ.toRingHom u) j = τ (ICv.coord u (shZ ρ.symm j)) := by
  unfold ICv.coord shZ
  split <;> rfl

lemma Dense.shift (hd : Dense H P) (ρ : Equiv.Perm I) (τ : L ≃+* L)
    (W : Subring L) (hw : ∀ x ∈ W, τ x ∈ W)
    (i : R →+* L) (hi : ∀ t, i t ∈ W) (z : H → T → L) (hz : ∀ x t, τ (z x t) = z x t)
    (a : U I L) (ha : a ∈ P) (hb : sh ρ τ.toRingHom a ∈ P)
    (hx : ∀ x : H, sh ρ τ.toRingHom x.val = x.val)
    (f : Z I → MvPolynomial T R) (h : T → MvPolynomial (Z I) R)
    (hf : ∀ x : H, ∀ j, ICv.coord (a*x.val*a⁻¹) j = eval₂ i (z x) (f j))
    (hh : ∀ x : H, ∀ j, z x j = eval₂ i (ICv.coord (a*x.val*a⁻¹)) (h j)) :
    let A := sh ρ τ.toRingHom a * a⁻¹
    ∀ y ∈ P, (∀ j, ICv.coord y j ∈ W) →
      (∀ j, ICv.coord (A*y*A⁻¹) j ∈ W) ∧ ∀ j, ICv.coord (A⁻¹*y*A) j ∈ W := by
  let b := sh ρ τ.toRingHom a
  let k := τ.toRingHom.comp i
  have hk (r) : k r ∈ W := hw _ (hi _)
  have ec (x : H) (j : Z I) : ICv.coord (b*x.val*b⁻¹) j =
      τ (ICv.coord (a*x.val*a⁻¹) (shZ ρ.symm j)) := by
    rw [←coordSh,map_mul,map_mul,map_inv,hx]
  have ff (x : H) (j : Z I) : ICv.coord (b*x.val*b⁻¹) j =
      eval₂ k (z x) (f (shZ ρ.symm j)) := by
    rw [ec,hf]
    exact (congrArg (fun u => eval₂ k u (f (shZ ρ.symm j)))
      (show τ.toRingHom ∘ z x = z x from funext (hz x))) ▸
      (eval₂_comp_left τ.toRingHom i (z x) _)
  have hh' (x : H) (t : T) : z x t =
      eval₂ k (ICv.coord (b*x.val*b⁻¹)) (rename (shZ ρ) (h t)) := by
    have e : ICv.coord (b*x.val*b⁻¹) ∘ shZ ρ = τ.toRingHom ∘ ICv.coord (a*x.val*a⁻¹) := by
      funext j
      rw [Function.comp_apply,ec]
      simp [shZ]
    rw [eval₂_rename,e,←eval₂_comp_left,←hh]
    exact (hz _ _).symm
  intro A y hy hyW
  refine ⟨hd.bridge W k i hk hi z a b ha _ h ff hh y hy hyW,?_⟩
  have ht := hd.bridge W i k hi hk z b a hb f _ hf hh' y hy hyW
  rw [show a*b⁻¹ = A⁻¹ by dsimp [A,b]; group,inv_inv] at ht
  exact ht

end Shift

section FinalShift
variable {I L : Type} [Fintype I] [DecidableEq I] [Field L]

lemma coordsBoth (O' : ValuationSubring L) (a : U I L) :
    (∀ j, ICv.coord a j ∈ O') ↔ (∀ i j, a.val i j ∈ O' ∧ a.inv i j ∈ O') := by
  constructor
  · intro h i j; exact ⟨h (true,i,j),h (false,i,j)⟩
  rintro h ⟨b,i,j⟩
  cases b
  · exact (h _ _).2
  · exact (h _ _).1

lemma coordsInv (O' : ValuationSubring L) {a : U I L}
    (ha : ∀ j, ICv.coord a j ∈ O') : ∀ j, ICv.coord a⁻¹ j ∈ O' :=
  (coordsBoth _ _).mpr fun i j => ((coordsBoth _ _).mp ha i j).symm

lemma coordsMul (O' : ValuationSubring L) {a b : U I L}
    (ha : ∀ j, ICv.coord a j ∈ O') (hb : ∀ j, ICv.coord b j ∈ O') :
    ∀ j, ICv.coord (a*b) j ∈ O' := by
  have a' := (coordsBoth _ _).mp ha
  have b' := (coordsBoth _ _).mp hb
  apply (coordsBoth _ _).mpr
  intro i j
  change (a.val*b.val) i j ∈ O' ∧ (b.inv*a.inv) i j ∈ O'
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact ⟨sum_mem fun t _ => mul_mem (a' i t).1 (b' t j).1,
    sum_mem fun t _ => mul_mem (b' i t).2 (a' t j).2⟩

lemma coordsConj (O' : ValuationSubring L) {b : U I L}
    (hb : ∀ j, ICv.coord b j ∈ O') (y : U I L) :
    (∀ j, ICv.coord y j ∈ O') ↔ ∀ j, ICv.coord (b*y*b⁻¹) j ∈ O' := by
  constructor
  · exact fun hy => coordsMul O' (coordsMul O' hb hy) (coordsInv O' hb)
  intro hy
  have e := coordsMul O' (coordsMul O' (coordsInv O' hb) hy) hb
  simpa only [←mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using e

lemma finishShift {S : Set (MvPolynomial (Z I) ℤ)}
    {H P : Subgroup (U I L)} {K K' : Subgroup H}
    (F : U I L →* U I L) (D : Subfield L) (O' : ValuationSubring L)
    (hP : ∀ x, x ∈ P ↔ ICv.good S x)
    (hH : ∀ x, x ∈ H ↔ x ∈ P ∧ (∀ i j, x.val i j ∈ D) ∧ F x = x)
    (a b : U I L) (ha : a ∈ P) (hb : b ∈ P)
    (hbi : ∀ j, ICv.coord b j ∈ O')
    (hf : ∀ x ∈ P, cj (F b) x.val = cj (b*(F a*a⁻¹)⁻¹) x.val)
    (haFrac : ∀ x ∈ P, (∀ i j, x.val i j ∈ D) →
      (∀ i j, (a*x*a⁻¹).val i j ∈ D) ∧ (∀ i j, (a⁻¹*x*a).val i j ∈ D))
    (hbFrac : ∀ x ∈ P, (∀ i j, x.val i j ∈ D) →
      (∀ i j, (b*x*b⁻¹).val i j ∈ D) ∧ (∀ i j, (b⁻¹*x*b).val i j ∈ D))
    (hK : ∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ O' ∧ x.val.inv i j ∈ O')
    (hK' : ∀ x : H, x ∈ K' ↔ ∀ j, ICv.coord (a*x.val*a⁻¹) j ∈ O') :
    ∃ c : U I L, ICv.good S c ∧
      (∃ b : U I L, ICv.good S b ∧ (∀ i, ICv.coord b i ∈ O') ∧ c = b*a) ∧
      ∃ hc : ∀ x : U I L, (x ∈ H ↔ c*x*c⁻¹ ∈ H),
      ∀ x : H, (x ∈ K' ↔ (⟨c*x.val*c⁻¹,(hc x.val).mp x.property⟩ : H) ∈ K) := by
  let c := b*a
  have hc : c ∈ P := P.mul_mem hb ha
  have hF (x : U I L) (hx : x ∈ P) : (F c)⁻¹*x*(F c) = c⁻¹*x*c := by
    have he : (F b)⁻¹*x*(F b) = (b*(F a*a⁻¹)⁻¹)⁻¹*x*(b*(F a*a⁻¹)⁻¹) :=
      Units.ext (hf x hx)
    calc
      _ = (F a)⁻¹*((F b)⁻¹*x*(F b))*(F a) := by dsimp [c]; rw [map_mul]; group
      _ = _ := by rw [he]; dsimp [c]; group
  have linL (x : U I L) (hx : x ∈ H) : c*x*c⁻¹ ∈ H := by
    obtain ⟨hp,hd,he⟩ := (hH _).mp hx
    have hy := P.mul_mem (P.mul_mem hc hp) (P.inv_mem hc)
    refine (hH _).mpr ⟨hy,?_,?_⟩
    · rw [show c*x*c⁻¹ = b*(a*x*a⁻¹)*b⁻¹ by dsimp [c]; group]
      exact (hbFrac _ (P.mul_mem (P.mul_mem ha hp) (P.inv_mem ha)) (haFrac x hp hd).1).1
    · rw [map_mul,map_mul,map_inv,he]
      have hu := hF _ hy
      rw [show c⁻¹*(c*x*c⁻¹)*c = x by group] at hu
      calc
        _ = F c*((F c)⁻¹*(c*x*c⁻¹)*F c)*(F c)⁻¹ := by rw [hu]
        _ = _ := by group
  have linR (x : U I L) (hx : x ∈ H) : c⁻¹*x*c ∈ H := by
    obtain ⟨hp,hd,he⟩ := (hH _).mp hx
    refine (hH _).mpr ⟨P.mul_mem (P.mul_mem (P.inv_mem hc) hp) hc,?_,?_⟩
    · rw [show c⁻¹*x*c = a⁻¹*(b⁻¹*x*b)*a by dsimp [c]; group]
      exact (haFrac _ (P.mul_mem (P.mul_mem (P.inv_mem hb) hp) hb) (hbFrac x hp hd).2).2
    · rw [map_mul,map_mul,map_inv,he,hF x hp]
  have iffH (x : U I L) : x ∈ H ↔ c*x*c⁻¹ ∈ H := by
    refine ⟨linL x,fun hu => ?_⟩
    have hv := linR _ hu
    rwa [show c⁻¹*(c*x*c⁻¹)*c = x by group] at hv
  refine ⟨c,(hP c).mp hc,⟨b,(hP b).mp hb,hbi,rfl⟩,iffH,?_⟩
  intro x
  rw [hK',hK,←coordsBoth]
  change _ ↔ ∀ j, ICv.coord (c*x.val*c⁻¹) j ∈ O'
  rw [show c*x.val*c⁻¹ = b*(a*x.val*a⁻¹)*b⁻¹ by dsimp [c]; group]
  exact coordsConj O' hbi _
end FinalShift

section Link
open LFD
variable {F K I : Type} [Field F] [Field K] [Fintype I] [DecidableEq I]
    {v : Place F} {V : ValuationSubring (B F)} {ι : K →+* B F}
    {p n : ℕ} [Fact p.Prime] [CharP K p] {g : G F} {w : PS K →+* E V}
    {τ : E V ≃+* E V} {S : Set (MvPolynomial (Z I) ℤ)}

lemma coverConstants [IsAlgClosed K] (data : LocalData v V ι p n g w τ)
    (D : Subfield (E V)) (hD : D ≤ ground (coeV V))
    (k : Type) [Field k] {d : ℕ} (hd : 0 < d) :
    Subfield.closure (Set.range D.subtype ∪ {x : E V | x ^ (Nat.card k ^ d) = x}) ≤ Frac w := by
  rw [Subfield.closure_le]
  rintro y (⟨x,rfl⟩|hy)
  · exact data.base_le (hD x.property)
  change y ^ (Nat.card k ^ d) = y at hy
  by_cases h : Nat.card k = 0
  · rw [h,zero_pow hd.ne',pow_zero] at hy
    rw [←hy]
    exact one_mem _
  have hn : Nat.card k ≠ 1 := fun e =>
    zero_ne_one ((Nat.card_eq_one_iff_unique.mp e).1.elim (0:k) 1)
  obtain ⟨c,hc,_⟩ := algFixed (liftK w) (one_lt_pow₀ (by omega : 1 < Nat.card k) hd.ne') y hy
  exact Subfield.subset_closure ⟨PowerSeries.C c,hc⟩

lemma shiftedBasis {T : Type} [Fintype T] {H : Subgroup (U I K)} {P : Subgroup (U I (E V))}
    {b l : T → M I K} (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (hg : ∀ x, x ∈ P ↔ ICv.good S x) (r : Rec H b l) (A : U I (E V))
    (ht : ∀ y ∈ P, (∀ j, ICv.coord y j ∈ w.range) →
      (∀ j, ICv.coord (A*y*A⁻¹) j ∈ w.range) ∧ ∀ j, ICv.coord (A⁻¹*y*A) j ∈ w.range) :
    ∀ t, rm w.range (cj A⁻¹ ((liftK w).mapMatrix (b t))) ∧
      rm w.range (cj A⁻¹⁻¹ ((liftK w).mapMatrix (b t))) := by
  intro t
  obtain ⟨y,hy,ey⟩ := r.images t
  let x := ICv.mp (liftK w) y
  have hx : x ∈ P := (hg _).mpr (ICv.go (liftK w) ((hH y).mp hy))
  have hcoord (j : Z I) : ICv.coord x j ∈ w.range := by
    refine ⟨PowerSeries.C (ICv.coord y j),?_⟩
    rcases j with ⟨q,i,j⟩
    cases q <;> rfl
  obtain ⟨h₁,h₂⟩ := ht x hx hcoord
  rw [←ey,inv_inv]
  exact ⟨fun i j => h₁ (true,i,j),fun i j => h₂ (true,i,j)⟩

lemma loc_unfold (σ : G F →* Equiv.Perm I) (V : ValuationSubring (B F)) :
    closure {a : M I (E V) | ∃ b : M I (B F), ((∀ i j, IsSeparable F (b i j)) ∧
      ∀ g : G F, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ∧
        ∀ i j, a i j = coeV V (b i j)} = Loc (splitD F I) σ (coeV V) := by
  apply congrArg closure
  ext a
  apply exists_congr
  intro b
  have he : ((∀ i j, IsSeparable F (b i j)) ∧
      ∀ g : G F, ∀ i j, b (σ g i) (σ g j) = g (b i j)) ↔
      fixM (splitD F I) σ b := by
    apply and_congr_right
    intro _
    apply forall_congr'
    intro g
    change _ ↔ tw (splitD F I) σ g b = b
    rw [spEq]
    constructor
    · intro h
      ext i j
      simpa using (h ((σ g).symm i) ((σ g).symm j)).symm
    · intro h i j
      have e := congrArg (fun x => x (σ g i) (σ g j)) h
      simpa using e.symm
  rw [he]
  exact and_congr_right fun _ => Matrix.ext_iff
end Link

end
end DescJ

namespace LFD
noncomputable section
variable {K F : Type} [Field K] [Field F] {v : Place F} {V : ValuationSubring (B F)}
  {ι : K →+* B F} {p n : ℕ} [Fact p.Prime] [CharP K p] {g : G F} {w : PS K →+* E V}
  {τ : E V ≃+* E V}
lemma LocalData.highChart [CharP F p] [IsAlgClosed K] (h : LocalData v V ι p n g w τ)
    (hv : V.comap (algebraMap F (B F)) = v.val) (m : ℕ) (he : p^m ≠ 0) :
    ∃ u : PS K →+* E V, Function.Injective u ∧ (∀ z, u z ∈ O V) ∧ (liftK u = liftK w) ∧
      (little u he = w) ∧ (∀ z, τ (u z) = u (PowerSeries.map (fr K p n) z)) ∧
      (∀ x : E V, x^(p^m) ∈ w.range → x ∈ u.range) := by
  have hp := (Fact.out : p.Prime).ne_zero
  haveI : CharP (E V) p := CharP.of_ringHom_of_ne_zero (emb V) p hp
  haveI : IsDiscreteValuationRing v.val := v.property
  obtain ⟨t,ht,hxw⟩ := h.uni
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (B F) t.val)
    (Nat.pos_of_ne_zero he)
  let b := coeV V a
  have eb : b ^ p ^ m = emb V t.val := by
    unfold b
    rw [←map_pow,ha]
    rfl
  have hb : b ∈ O V := by
    change Valued.v (R:=E V) b ≤ 1
    apply (pow_le_one_iff_of_nonneg zero_le he).mp
    rw [←map_pow,eb]
    exact (TMA.memV _ _ hv _).mpr t.property
  have hpw := genUniform v V hv t ht
  have htb : Tendsto (fun n : ℕ => b ^ n) atTop (𝓝 0) :=
    powRoot (m:=p^m) hb (by rw [eb];exact hpw)
  obtain ⟨u,hi,hx,hu⟩ := getEv (liftK w) (fun z => h.sub.mem _) hb htb
  have h0 : b ≠ 0 := by
    intro h0
    rw [h0,zero_pow he] at eb
    exact ht.ne_zero (Subtype.ext ((map_eq_zero _).mp eb.symm))
  have es : little u he PowerSeries.X = w PowerSeries.X := by
    change u (PowerSeries.expand _ he PowerSeries.X) = _
    rw [PowerSeries.expand_X,map_pow,hx,eb,hxw]
  have ei : liftK (little u he) = liftK w := by
    rw [←hi]
    ext z
    change u (PowerSeries.expand _ he (PowerSeries.C z)) = u (PowerSeries.C z)
    rw [PowerSeries.expand_C]
  have ht' : Tendsto (fun j : ℕ => w PowerSeries.X ^ j) atTop (𝓝 0) := by
    rw [hxw]
    exact hpw
  have el : little u he = w := by
    apply RingHom.ext
    intro z
    have eu (j : ℕ) := tailP (u:=little u he) (fun _ => hu _) z j
    simp only [es,ei] at eu
    exact tendsto_nhds_unique (limitPart ht' z eu) (limitPart ht' z (tailP h.sub.mem z))
  have high (z : PS K) : u z ^ (p^m) = w (PowerSeries.map (fr K p m) z) := by
    rw [←map_pow,←PowerSeries.map_iterateFrobenius_expand p hp z m,
      PowerSeries.map_expand,←el]
    rfl
  refine ⟨u,psInj u (hx ▸ h0),hu,hi,el,?_,?_⟩
  · intro z
    apply iterateFrobenius_inj (E V) p m
    rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow,high,h.act,high]
    apply congrArg w
    ext j
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map]
    exact map_pow (fr K p n) _ _
  intro x hx'
  obtain ⟨z,hz⟩ := hx'
  choose s hs using fun i : ℕ =>
    IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff i z) (Nat.pos_of_ne_zero he)
  let y := PowerSeries.mk s
  have ey : PowerSeries.map (fr K p m) y = z := by
    ext i
    rw [PowerSeries.coeff_map,show y = _ from rfl,PowerSeries.coeff_mk]
    exact hs _
  refine ⟨y,iterateFrobenius_inj (E V) p m ?_⟩
  rw [iterateFrobenius_def,iterateFrobenius_def,high,ey,hz]

end
end LFD
open Filter Topology TMA ResearchSupport.Defs.Ramanujan EnvB ITw AdjL
namespace LiftE
noncomputable section
section Lifting
open Polynomial IsLocalRing
structure Branch (K L : Type) [Field K] [Field L] (V : ValuationSubring L) where
  w : PS K →+* L
  inj : Function.Injective w
  mem : ∀ z, w z ∈ V
  ini : residue V ⟨w PowerSeries.X,mem _⟩ = 0

variable {K F : Type} [Field K] [Field F] {V : ValuationSubring (B F)}
    {v : Branch K (B F) V} {x y : B F}

def Entry (v : Branch K (B F) V) (x : B F) := x ∈ v.w.range

lemma Entry.mem (h : Entry v x) : x ∈ V := by
  obtain ⟨a,rfl⟩ := h
  exact v.mem _

lemma Entry.inv (hu : Entry v x) (hi : x⁻¹ ∈ V) : Entry v x⁻¹ := by
  by_cases hn : x = 0
  · rw [hn,inv_zero]; exact v.w.range.zero_mem
  obtain ⟨z,hz⟩ := hu
  let r := v.w.codRestrict V v.mem
  have hzr : residue V (r z) ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit,isUnit_iff_exists_inv]
    refine ⟨⟨_,hi⟩,Subtype.ext ?_⟩
    change v.w z * x⁻¹ = 1
    rw [hz,mul_inv_cancel₀ hn]
  have hzu : IsUnit z := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
    intro hh
    obtain ⟨t,ht⟩ := PowerSeries.X_dvd_iff.mpr hh
    have hr : residue V (r PowerSeries.X) = 0 := v.ini
    exact hzr (by rw [ht,map_mul,map_mul,hr,zero_mul])
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hzu
  refine ⟨t,?_⟩
  have hz' := congrArg v.w ht
  rw [map_mul,map_one,hz] at hz'
  exact (inv_eq_of_mul_eq_one_right hz').symm

lemma Entry.mul (hx : Entry v x) (hy : Entry v y) : Entry v (x*y) := v.w.range.mul_mem hx hy
lemma Entry.pow (hx : Entry v x) (n : ℕ) : Entry v (x^n) := v.w.range.pow_mem hx n

variable {P : Polynomial (B F)}
lemma unramRootMonic [IsAlgClosed K] (hm : P.Monic) (hu : ∀ n, Entry v (P.coeff n))
    (h : x ∈ V) (hx : P.eval x = 0) (hd : P.derivative.eval x ≠ 0)
    (hdi : (P.derivative.eval x)⁻¹ ∈ V) : Entry v x := by
  have hp : P ∈ (Polynomial.mapRingHom v.w).range := by
    rw [Polynomial.mem_map_range]
    exact hu
  obtain ⟨Q,hq⟩ := hp
  change Q.map v.w = P at hq
  have hQ : Q.Monic := v.inj.monic_map_iff.mpr (hq.symm ▸ hm)
  let a : V := ⟨x,h⟩
  let r := v.w.codRestrict V v.mem
  have hr : residue V (r PowerSeries.X) = 0 := v.ini
  have ev (f : Polynomial (PS K)) : (f.eval₂ r a).val = (f.map v.w).eval x := by
    change V.subtype (f.eval₂ r a) = _
    rw [Polynomial.hom_eval₂,Polynomial.eval₂_eq_eval_map]
    rfl
  have ht : Q.eval₂ r a = 0 := by
    apply Subtype.ext
    rw [ev,hq,hx]
    rfl
  have hz : residue V (Q.derivative.eval₂ r a) ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit,isUnit_iff_exists_inv]
    refine ⟨⟨_,hdi⟩,Subtype.ext ?_⟩
    change (Q.derivative.eval₂ r a).val * (P.derivative.eval x)⁻¹ = 1
    rw [ev,←Polynomial.derivative_map,hq,mul_inv_cancel₀ hd]
  obtain ⟨z,hz⟩ := henselPS (residue _) r hr Q hQ a ht hz
  exact ⟨z,congrArg Subtype.val hz⟩

lemma unramRoot [IsAlgClosed K] (hc : ∀ n, P.coeff n ∈ V)
    (hu : ∀ n, Entry v (P.coeff n)) (hl : P.leadingCoeff ≠ 0)
    (hli : P.leadingCoeff⁻¹ ∈ V) (hx : P.eval x = 0)
    (hd : P.derivative.eval x ≠ 0) (hdi : (P.derivative.eval x)⁻¹ ∈ V) :
    x ∈ V ∧ Entry v x := by
  have h := rootMem hc hl hli hx
  have hm := monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.mp hl)
  have hd' : (P * C P.leadingCoeff⁻¹).derivative.eval x =
      P.derivative.eval x * P.leadingCoeff⁻¹ := by
    rw [derivative_mul,derivative_C,mul_zero,add_zero,eval_mul,eval_C]
  refine ⟨h,unramRootMonic hm ?_ h ?_ ?_ ?_⟩
  · intro n
    rw [coeff_mul_C]
    exact (hu n).mul ((hu P.natDegree).inv hli)
  · rw [eval_mul,hx,zero_mul]
  · rw [hd']
    exact mul_ne_zero hd (inv_ne_zero hl)
  · rw [hd',mul_inv_rev,inv_inv]
    exact mul_mem (hc P.natDegree) hdi

lemma unramBezout [IsAlgClosed K] (hc : ∀ n, P.coeff n ∈ V)
    (hu : ∀ n, Entry v (P.coeff n)) (hl : P.leadingCoeff ≠ 0)
    (hli : P.leadingCoeff⁻¹ ∈ V) (hx : P.eval x = 0)
    {U W : Polynomial (B F)} {b : B F}
    (hw : ∀ n, W.coeff n ∈ V) (hb : b ≠ 0) (hbi : b⁻¹ ∈ V)
    (e : U * P + W * P.derivative = C b) : x ∈ V ∧ Entry v x := by
  have h := rootMem hc hl hli hx
  have wh : W.eval x ∈ V := by
    rw [eval_eq_sum_range]
    exact V.sum_mem fun _ _ => mul_mem (hw _) (V.pow_mem h _)
  have eb := congrArg (eval x) e
  rw [eval_add,eval_mul,hx,mul_zero,zero_add,eval_mul,eval_C] at eb
  have hd : P.derivative.eval x ≠ 0 := fun he => hb (by rw [← eb,he,mul_zero])
  refine unramRoot hc hu hl hli hx hd ?_
  have he : (P.derivative.eval x)⁻¹ = W.eval x * b⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [←mul_assoc,mul_comm _ (W.eval x),eb,mul_inv_cancel₀ hb]
  rw [he]
  exact mul_mem wh hbi

variable {A : Type} [CommRing A]

lemma unramMapRoot [IsAlgClosed K] {h a : A} {Q H W : Polynomial A}
    (hl : Q.leadingCoeff ∣ h) (ha : a ∣ h)
    (e : H * Q + W * Q.derivative = C a)
    (φ : A →+* B F) (hφ : ∀ z, φ z ∈ V ∧ Entry v (φ z))
    (hne : φ h ≠ 0) (hi : (φ h)⁻¹ ∈ V) (hx : Q.eval₂ φ x = 0) :
    x ∈ V ∧ Entry v x := by
  have divs (q : A) (hq : q ∣ h) : φ q ≠ 0 ∧ (φ q)⁻¹ ∈ V := by
    obtain ⟨r,hr⟩ := hq
    have he : φ q * φ r = φ h := by rw [hr,map_mul]
    refine ⟨fun hz => hne (by rw [← he,hz,zero_mul]),?_⟩
    rw [show (φ q)⁻¹ = φ r * (φ h)⁻¹ by
      apply inv_eq_of_mul_eq_one_right
      rw [←mul_assoc,he,mul_inv_cancel₀ hne]]
    exact mul_mem (hφ r).1 hi
  obtain ⟨hln,hli⟩ := divs _ hl
  obtain ⟨han,hai⟩ := divs _ ha
  rw [eval₂_eq_eval_map] at hx
  have lc := leadingCoeff_map_of_leadingCoeff_ne_zero φ hln
  have em : H.map φ * Q.map φ + W.map φ * (Q.map φ).derivative = C (φ a) := by
    rw [derivative_map, ←Polynomial.map_mul, ←Polynomial.map_mul,
      ←Polynomial.map_add,e,Polynomial.map_C]
  refine unramBezout ?_ ?_ (lc.symm ▸ hln) (lc.symm ▸ hli) hx ?_ han hai em
  · intro i
    rw [coeff_map]
    exact (hφ _).1
  · intro i
    rw [coeff_map]
    exact (hφ _).2
  · intro i
    rw [coeff_map]
    exact (hφ _).1

lemma unramLift {A D T : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (p : ℕ) [Fact p.Prime] [CharP A p] (d : T → D)
    (K : Type) [Field K] [IsAlgClosed K] {F : Type} [Field F]
    (V : ValuationSubring (B F)) (v : Branch K (B F) V)
    :
    ∃ h : A, h ≠ 0 ∧ ∀ φ : A →+* B F,
    (∀ a, φ a ∈ V ∧ Entry v (φ a)) → φ h ≠ 0 → (φ h)⁻¹ ∈ V →
    ∃ ψ : D →+* B F, (∀ a, ψ (algebraMap A D a) = φ a) ∧
    ∃ m : ℕ, ∀ i, ψ (d i) ∈ V ∧ Entry v (ψ (d i) ^ p^m) := by
  classical
  obtain ⟨h,m,P,U,W,b,hh,hb,hψ⟩ := TwistFiber.separable_lift (A:=A) p d
  refine ⟨h,hh,?_⟩
  intro φ hφ hne hi
  obtain ⟨ψ,hψ,hP⟩ := hψ _ φ hne
  let := Fintype.ofFinite T
  let M := Finset.univ.sup m
  refine ⟨ψ,hψ,M,?_⟩
  intro i
  obtain ⟨hc,hd,he⟩ := hb i
  obtain ⟨hx,hu⟩ := unramMapRoot hc hd he φ hφ hne hi (hP i)
  have hm : m i ≤ M := Finset.le_sup (f:=m) (Finset.mem_univ i)
  have hp : p.Prime := Fact.out
  refine ⟨memOfPowV (pow_ne_zero _ hp.ne_zero) hx,?_⟩
  rw [←Nat.add_sub_of_le hm, pow_add, pow_mul]
  exact hu.pow _

end Lifting

lemma shiftLift {X F K T : Type} [Group X] [Field F] [Field K] [Algebra K (B F)]
    [Finite T] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A D : Subalgebra K (X → B F)} [IsDomain D] [Algebra.FiniteType K D]
    (hAD : A ≤ D) (d : T → D) {Y : Set X} {V : ValuationSubring (B F)} {v : Branch K (B F) V}
    (hd : DenseC A Y) (hc : ValC A Y) (hk : ∀ a, algebraMap K (B F) a ∈ V)
    {x : X} (hx : ∀ y ∈ Y, ∀ a ∈ A, a (x*y) ∈ v.w.range)
    (hi : ∀ y ∈ Y, Bounded A V (x⁻¹*y)) (ht : ∀ a ∈ A, (fun z : X => a (x*z)) ∈ extS A) :
    ∃ (y : X) (_ : y ∈ Y) (ψ : D →+* B F) (m : ℕ),
      (∀ a : D, a.val ∈ A → ψ a = a.val (x*y)) ∧
      ∀ i, ψ (d i) ∈ V ∧ Entry v (ψ (d i) ^ p^m) := by
  let i := Subalgebra.inclusion hAD
  let : IsDomain A := Function.Injective.isDomain i (Subalgebra.inclusion_injective hAD)
  let : Algebra A D := i.toRingHom.toAlgebra
  let : IsScalarTower K A D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FaithfulSMul A D :=
    (faithfulSMul_iff_algebraMap_injective A D).mpr (Subalgebra.inclusion_injective hAD)
  let : Algebra.FiniteType A D := Algebra.FiniteType.of_restrictScalars_finiteType K A D
  let : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap K A) p (Fact.out : p.Prime).ne_zero
  obtain ⟨h,hn,hh⟩ := unramLift (A:=A) p d K V v
  obtain ⟨y,hy,hn',hi'⟩ := shiftPoint hd hc hk
    (fun y hy a ha => Entry.mem (v:=v) (hx y hy a ha)) hi h.property
      (fun e => hn (Subtype.ext e)) (ht _ h.property)
  let φ := (Pi.evalRingHom (fun _ : X => B F) (x*y)).comp A.val.toRingHom
  obtain ⟨ψ,hψ,m,hm⟩ := hh φ (fun a => ⟨Entry.mem (v:=v) (hx y hy _ a.property),hx y hy _ a.property⟩) hn' hi'
  exact ⟨y,hy,ψ,m,fun a ha => hψ ⟨a.val,ha⟩,hm⟩

section Common
open MvPolynomial
variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
    {S : Set (MvPolynomial (Z I) ℤ)} {H : Subgroup (U I K)} (P : Subgroup (U I L))

lemma coordDomainH [IsAlgClosed K] [(vanI (pts H)).IsPrime]
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ P ↔ ICv.good S x) :
    IsDomain (coordA P K) := by
  have test (f : coordA P K) : ∃ p : R (Z I) K, ∀ (x : U I K) (hx : x ∈ H),
      f.val ⟨ICv.mp (algebraMap K L) x,(hg _).mpr (ICv.go _ ((hH x).mp hx))⟩ =
        algebraMap K L (aeval (ICv.coord x) p) := by
    obtain ⟨p,hp⟩ := coordPoly P f.property
    exact ⟨p, fun x hx => (hp _).trans (pointEv (IsScalarTower.toAlgHom K K L) x p).symm⟩
  have rev (f : coordA P K) (p : R (Z I) K)
      (hp : ∀ (x : U I K) (hx : x ∈ H),
        f.val ⟨ICv.mp (algebraMap K L) x,(hg _).mpr (ICv.go _ ((hH _).mp hx))⟩ =
        algebraMap K L (aeval (ICv.coord x) p)) (hz : p ∈ vanI (pts H)) : f = 0 := by
    by_contra h
    obtain ⟨y,⟨x,hx,ex⟩,hn⟩ := denseCoord P hH hg _ f.property (fun e => h (Subtype.ext e))
    have e := hp x hx
    rw [memI.mp hz x hx,map_zero] at e
    exact hn (Eq.trans (congrArg f.val (Subtype.ext ex.symm)) e)
  have : NoZeroDivisors (coordA P K) := by
    constructor
    intro f g e
    obtain ⟨p,hp⟩ := test f
    obtain ⟨q,hq⟩ := test g
    have he : p*q ∈ vanI (pts H) := by
      apply memI.mpr
      intro x hx
      apply (algebraMap K L).injective
      rw [map_mul,map_mul,←hp x hx,←hq x hx,map_zero]
      exact congrFun (congrArg Subtype.val e) _
    exact (Ideal.IsPrime.mem_or_mem inferInstance he).imp (rev f p hp) (rev g q hq)
  exact NoZeroDivisors.to_isDomain _

end Common
section Restoring
variable {K F I : Type} [Field K] [Field F] [Fintype I] [DecidableEq I]
    {V : ValuationSubring (B F)} {q : Branch K (B F) V}

lemma backPower {p m : ℕ} [Fact p.Prime] [CharP F p] [IsAlgClosed K] [Algebra K (B F)]
    (hk : ∀ a, algebraMap K (B F) a ∈ q.w.range) {P : Subgroup (U I (B F))} {H : Subgroup (U I K)}
    (z y : P) (hy : y ∈ constY P H) (hz : ∀ i, Entry q (xyz P i z ^ p^m)) :
    ∀ i j, Entry q ((z.val*y.val⁻¹).val i j ^ p^m) ∧
      Entry q ((z.val*y.val⁻¹).inv i j ^ p^m) := by
  let φ := iterateFrobenius (B F) p m
  have prod (x a : M I (B F)) (hx : ∀ i j, Entry q (x i j ^ p^m))
      (ha : ∀ i j, Entry q (a i j ^ p^m)) (i j : I) :
      Entry q ((x * a) i j ^ p^m) := by
    have rx : rm q.w.range (φ.mapMatrix x) := fun s t => hx s t
    have ra : rm q.w.range (φ.mapMatrix a) := fun s t => ha s t
    have r := rx.mul ra
    rw [←map_mul] at r
    exact r i j
  obtain ⟨k,_,ek⟩ := hy
  have cy (b : Bool) (i j : I) : Entry q (ICv.coord y.val (b,i,j) ^ p^m) := by
    rw [←ek]
    rw [show ICv.coord (ICv.mp (algebraMap K (B F)) k) (b,i,j) =
      algebraMap K (B F) (ICv.coord k (b,i,j)) by cases b <;> rfl]
    rw [←map_pow]
    exact hk _
  intro i j
  exact ⟨prod z.val.val y.val.inv (fun s t => hz (true,s,t)) (cy false) i j,
    prod y.val.val z.val.inv (cy true) (fun s t => hz (false,s,t)) i j⟩
end Restoring

lemma repPS {F K I T : Type} [Field F] [Field K] [Fintype I] [DecidableEq I] [Fintype T]
    {V : ValuationSubring (B F)}
    {H : Subgroup (U I K)} {H' : Subgroup (U I (B F))}
    {S : Set (MvPolynomial (ICv.Z I) ℤ)} {b₀ l₀ : T → M I K}
    (p : ℕ) [Fact p.Prime] [CharP F p] [CharP K p] [IsAlgClosed K] [(vanI (pts H)).IsPrime]
    (q : Branch K (B F) V) (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (hg : ∀ x, x ∈ H' ↔ ICv.good S x) (r : Rec H b₀ l₀) (w : U I (B F)) (hw : w ∈ H')
    (ht : ∀ t, rm q.w.range (cj w ((liftK q.w).mapMatrix (b₀ t))) ∧
       rm q.w.range (cj w⁻¹ ((liftK q.w).mapMatrix (b₀ t)))) :
    ∃ (m : ℕ) (z : U I (B F)), (∀ a ∈ alg H', cj z a = cj w a) ∧ z ∈ H' ∧
      (∀ i j, Entry q (z.val i j ^ p^m) ∧ Entry q (z.inv i j ^ p^m)) ∧
      (∀ t, rm q.w.range (cj z ((liftK q.w).mapMatrix (b₀ t))) ∧
        rm q.w.range (cj z⁻¹ ((liftK q.w).mapMatrix (b₀ t)))) := by
  let ι := liftK q.w
  let := ι.toAlgebra
  let x : H' := ⟨w,hw⟩
  let A := adA H' b₀
  let D := coordA H' K
  let C := q.w.range
  have hk' (a : K) : algebraMap K (B F) a ∈ C := ⟨PowerSeries.C a,rfl⟩
  have hx : ∀ a ∈ A, a x ∈ C := by
    apply adAt C hk'
    exact fun t i j => ⟨(ht t).1 i j,(ht t).2 i j⟩
  have hi : ∀ a ∈ A, a x⁻¹ ∈ C := by
    apply adAt C hk'
    intro t i j
    change cj w⁻¹ (ι.mapMatrix (b₀ t)) i j ∈ C ∧ cj w⁻¹⁻¹ (ι.mapMatrix (b₀ t)) i j ∈ C
    rw [inv_inv]
    exact ⟨(ht t).2 i j,(ht t).1 i j⟩
  have dx : ∀ y ∈ constY H' H, ∀ a ∈ A, a (x*y) ∈ C :=
    fun y hy a ha => hx _ (rightAd r hH hg y hy _ ha)
  have di : ∀ y ∈ constY H' H, Bounded A V (x⁻¹*y) :=
    fun y hy a ha => Entry.mem (v:=q) (hi _ (rightAd r hH hg y hy _ ha))
  have dom : IsDomain D := coordDomainH H' hH hg
  have ft : Algebra.FiniteType K D :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range (xyz H'))
  let d : Z I → D := fun i => ⟨xyz H' i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have dens : DenseC A (constY H' H) :=
    fun f hf => denseCoord H' hH hg _ (adLe H' b₀ hf)
  have vals : ValC A (constY H' H) :=
    fun f hf => valCoord H' H _ (adLe H' b₀ hf)
  obtain ⟨y,hy,ψ,m,hψ,he⟩ := shiftLift (v:=q) p (adLe H' b₀) d dens vals
    (fun c => Entry.mem (v:=q) (hk' c)) dx di (leftAd r hH hg x)
  have hc (a : K) : ψ (algebraMap K D a) = algebraMap K (B F) a :=
    hψ _ (A.algebraMap_mem a)
  obtain ⟨z,hz⟩ := coordPoint hg ψ hc
  have eq (f : H' → B F) (hf : f ∈ A) : f z = f (x*y) :=
    (hz ⟨f,adLe H' b₀ hf⟩).symm.trans (hψ _ hf)
  obtain ⟨same,rev⟩ := backSame hH hg r x z y eq
  refine ⟨m,z.val*y.val⁻¹,same,H'.mul_mem z.property (H'.inv_mem y.property),
    backPower hk' z y hy ?_,?_⟩
  · intro i
    have h := (he i).2
    rw [hz] at h
    exact h
  intro t
  have mem : ι.mapMatrix (b₀ t) ∈ alg H' := by
    obtain ⟨a,ha,ea⟩ := r.images t
    rw [←ea]
    exact gmem ⟨ICv.mp ι a,(hg _).mpr (ICv.go ι ((hH _).mp ha))⟩
  have erev : cj (z.val*y.val⁻¹)⁻¹ (ι.mapMatrix (b₀ t)) = cj w⁻¹ (ι.mapMatrix (b₀ t)) := rev t
  change rm C (cj (z.val*y.val⁻¹) (ι.mapMatrix (b₀ t))) ∧ rm C (cj (z.val*y.val⁻¹)⁻¹ (ι.mapMatrix (b₀ t)))
  rw [same _ mem,erev]
  exact ht t
section Extension
open IsLocalRing
variable {K L F : Type} [Field K] [Field L] [Field F]
  {v : Place F} {V : ValuationSubring (B F)} {w : PS K →+* E V}

lemma getBranch (hw : IntegralPS v V w) (e : E V →+* L) :
    ∃ (W : ValuationSubring L) (q : Branch K L W), q.w = e.comp w := by
  let f := e.comp (O V).subtype
  obtain ⟨W,h,loc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hm (x) : e (w x) ∈ W := h ⟨_,hw.mem x⟩
  let t : O V := ⟨_,hw.mem PowerSeries.X⟩
  let φ : (O V) →+* W := f.codRestrict W h
  have : IsLocalHom φ := loc
  have h0 : residue W (φ t) = 0 := by
    by_contra hn
    have hu : IsUnit t := IsUnit.of_map φ t ((residue_ne_zero_iff_isUnit _).mp hn)
    have hn' := (residue_ne_zero_iff_isUnit _).mpr hu
    exact hn' ((residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff _ _).mpr hw.ini))
  exact ⟨W,⟨e.comp w,e.injective.comp hw.inj,hm,h0⟩,rfl⟩

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    {P : Subgroup (U I (E V))} {H : Subgroup (U I K)}
    {S : Set (MvPolynomial (Z I) ℤ)} {b l : T → M I K}

lemma cjExt {D : Type} [Field D] (e : L →+* D) (x : U I L) (a : M I L) :
    e.mapMatrix (cj x a) = cj (ICv.mp e x) (e.mapMatrix a) := by
  rw [cj,map_mul,map_mul]
  rfl

lemma overExt [IsAlgClosed K] [(vanI (pts H)).IsPrime] (p : ℕ) [Fact p.Prime]
    [CharP F p] [CharP K p] (hw : IntegralPS v V w)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ P ↔ ICv.good S x) (r : Rec H b l)
    (a : U I (E V)) (ha : a ∈ P)
    (ht : ∀ t, rm w.range (cj a ((liftK w).mapMatrix (b t))) ∧
        rm w.range (cj a⁻¹ ((liftK w).mapMatrix (b t)))) :
    let e := algebraMap (E V) (B (E V))
    ∃ (m : ℕ) (z : U I (B (E V))), ICv.good S z ∧
      (∀ x ∈ P, cj z (e.mapMatrix x.val) = cj (ICv.mp e a) (e.mapMatrix x.val)) ∧
      (∀ i j, (z.val i j ^ p^m) ∈ (e.comp w).range ∧ (z.inv i j ^ p^m) ∈ (e.comp w).range) ∧
      (∀ t, rm (e.comp w).range (cj z ((liftK (e.comp w)).mapMatrix (b t))) ∧
        rm (e.comp w).range (cj z⁻¹ ((liftK (e.comp w)).mapMatrix (b t)))) := by
  intro e
  have : CharP (E V) p := CharP.of_ringHom_of_ne_zero (emb V) p (Fact.out : p.Prime).ne_zero
  obtain ⟨W,q,eq⟩ := getBranch hw e
  let := (liftK q.w).toAlgebra
  obtain ⟨D,hD⟩ := ICv.groupE (liftK q.w) S H hH
  have hm (x : U I (E V)) (hx : x ∈ P) : ICv.mp e x ∈ D :=
    (hD _).mpr (ICv.go _ ((hg _).mp hx))
  have test (x : U I (E V)) (t : T) (h : rm w.range (cj x ((liftK w).mapMatrix (b t)))) :
      rm q.w.range (cj (ICv.mp e x) ((liftK q.w).mapMatrix (b t))) := by
    rw [eq]
    have hd : (liftK (e.comp w)).mapMatrix (b t) = e.mapMatrix ((liftK w).mapMatrix (b t)) := rfl
    rw [hd,←cjExt]
    intro i j
    obtain ⟨s,hs⟩ := h i j
    exact ⟨s,congrArg e hs⟩
  have ht' (t) := And.intro (test a t (ht t).1) (test a⁻¹ t (ht t).2)
  simp only [map_inv] at ht'
  obtain ⟨m,z,he,hz,hpow,hbase⟩ := repPS p q hH hD r _ (hm a ha) ht'
  refine ⟨m,z,(hD _).mp hz,fun x hx => he _ (gmem ⟨_,hm x hx⟩),?_,?_⟩
  · rw [←eq];exact hpow
  · rw [←eq];exact hbase

end Extension
section Series
variable {I T K L : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Field K] [Field L] [IsAlgClosed K] {S : Set (MvPolynomial (Z I) ℤ)}
    {H : Subgroup (U I K)} {b l : T → M I K}
    {p n m : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]

lemma pullHigh {u : PS K →+* L} {he : p ^ m ≠ 0} {z : L}
    (hz : z ^ p^m ∈ (little u he).range) : z ∈ u.range := by
  obtain ⟨a,ha⟩ := hz
  choose t ht using fun i : ℕ => IsAlgClosed.exists_pow_nat_eq (PowerSeries.coeff i a) (Nat.pos_of_ne_zero he)
  let x := PowerSeries.mk t
  have eq : PowerSeries.map (fr K p m) x = a := by
    ext i
    rw [PowerSeries.coeff_map,show x = _ from rfl,PowerSeries.coeff_mk]
    exact ht _
  refine ⟨x,iterateFrobenius_inj L p m ?_⟩
  rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow,←ha,
    ←PowerSeries.map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero x m,
    PowerSeries.map_expand,show PowerSeries.map (iterateFrobenius K p m) x = _ from eq]
  rfl

lemma descendPS [(vanI (pts H)).IsPrime] (he : p^m ≠ 0)
    (u : PS K →+* L) (hu : Function.Injective u)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (r : Rec H b l)
    (ρ : Equiv.Perm I) (hr : ∀ x ∈ H, rotU ρ x ∈ H) (hr' : ∀ x ∈ H, rotU ρ⁻¹ x ∈ H)
    (hq : 1 < p ^ n) (z : U I L) (hz : ICv.good S z)
    (hd : ∀ i j, z.val i j ^ p^m ∈ (little u he).range ∧ z.inv i j ^ p^m ∈ (little u he).range)
    (ht : ∀ t, rm (little u he).range (cj z ((liftK u).mapMatrix (b t))) ∧
      rm (little u he).range (cj z⁻¹ ((liftK u).mapMatrix (b t)))) :
    ∃ B' y : U I (PS K), ICv.good S B' ∧ Test H he B' ∧ Test H he B'⁻¹ ∧
      ICv.mp u y = z ∧ sh ρ (PowerSeries.map (fr K p n)) B' = B' * y := by
  let := (liftK u).toAlgebra
  obtain ⟨U₀,hU⟩ := ICv.groupE (liftK u) S H hH
  obtain ⟨D,hD⟩ := restricted he r hH hu (P:=U₀.comap (ICv.mp u))
    (fun x => (hU _).trans (goodOfMap u hu x))
  obtain ⟨y,hy⟩ := ringLift u hu z (fun i j =>
    ⟨pullHigh (u:=u) (he:=he) (hd i j).1,pullHigh (u:=u) (he:=he) (hd i j).2⟩)
  have liftTest (a : U I (PS K)) (q : U I L) (heq : ICv.mp u a = q)
      (hh : ∀ t, rm (little u he).range (cj q ((liftK u).mapMatrix (b t)))) : Test H he a := by
    have hw (t : T) : rm (rootRing u he) (cj (ICv.mp u a) ((liftK u).mapMatrix (b t))) := by
      rw [heq]
      intro i j
      obtain ⟨s,hs⟩ := hh t i j
      exact ⟨_,⟨s,rfl⟩,hs⟩
    intro x hx
    exact testOfBase he r hH hu a hw _ (ICv.go _ ((hH _).mp hx)) (rm.const he x.val)
  have hm : y ∈ D := by
    refine (hD _).mpr ⟨(goodOfMap u hu _).mp (by rw [hy];exact hz),
      liftTest y z hy (fun t => (ht t).1),liftTest y⁻¹ z⁻¹ ?_ (fun t => (ht t).2)⟩
    rw [map_inv,hy]
  obtain ⟨a,ha,ea⟩ := restrictedLang he hD hH ρ hr hr' p n hq hu y hm
  have t := (hD _).mp ha
  exact ⟨a,y,t.1,t.2.1,t.2.2,hy,ea⟩
end Series

lemma fracKeep {I T K L : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Field K] [Field L] [IsAlgClosed K] {S : Set (MvPolynomial (Z I) ℤ)}
    {H : Subgroup (U I K)} {b l : T → M I K} (hH : ∀ x, x ∈ H ↔ ICv.good S x)
    (r : Rec H b l) {e : ℕ} (he : e ≠ 0) (u : PS K →+* L) (y : U I (PS K))
    (hy : Test H he y) (x : U I L) (hx : ICv.good S x)
    (hm : ∀ i j, x.val i j ∈ LFD.Frac (little u he)) :
    ∀ i j, cj (ICv.mp u y) x.val i j ∈ LFD.Frac (little u he) := by
  let R := (LFD.Frac (little u he)).toSubring
  have le : rootRing u he ≤ R := by
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact Subfield.subset_closure (s:=Set.range (little u he)) ⟨z,rfl⟩
  have inc {v : M I L} (hv : rm (rootRing u he) v) : rm R v := fun i j => le (hv i j)
  have hb (t : T) := inc (hy.base r u t)
  have hc (t : T) := (inc (rm.const' he u (l t))).proj (show rm R x.val from hm)
  change rm R (cj (ICv.mp u y) x.val)
  rw [←r.gen hH (liftK u) x hx,cj_lin]
  exact rm.lin hb hc

open LFD
set_option maxHeartbeats 2500000 in
lemma solve {K F : Type} [Field K] [Field F] {v : Place F}
    {V : ValuationSubring (B F)} {ι : K →+* B F}
    {p n : ℕ} [Fact p.Prime] [CharP K p] {g : G F} {w : PS K →+* E V}
    {τ : E V ≃+* E V} {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [IsAlgClosed K] [CharP F p] {P : Subgroup (U I (E V))} {H : Subgroup (U I K)}
    {S : Set (MvPolynomial (Z I) ℤ)} {b l : T → M I K} [(vanI (pts H)).IsPrime]
    (data : LocalData v V ι p n g w τ) (hv : V.comap (algebraMap F (B F)) = v.val)
    (hH : ∀ x, x ∈ H ↔ ICv.good S x) (hg : ∀ x, x ∈ P ↔ ICv.good S x) (r : Rec H b l)
    (ρ : Equiv.Perm I) (hr : ∀ x ∈ H, rotU ρ x ∈ H) (hr' : ∀ x ∈ H, rotU ρ⁻¹ x ∈ H)
    (A : U I (E V)) (ha : A ∈ P) (ht : ∀ t, rm w.range (cj A ((liftK w).mapMatrix (b t))) ∧
      rm w.range (cj A⁻¹ ((liftK w).mapMatrix (b t)))) :
    ∃ B' ∈ P, (∀ j, ICv.coord B' j ∈ O V) ∧ (∀ x ∈ P, cj (sh ρ τ.toRingHom B') x.val = cj (B' * A) x.val) ∧
      (∀ x ∈ P, (∀ i j, x.val i j ∈ Frac w) → (∀ i j, (B'*x*B'⁻¹).val i j ∈ Frac w) ∧
          (∀ i j, (B'⁻¹*x*B').val i j ∈ Frac w)) := by
  have : CharP (E V) p := CharP.of_ringHom_of_ne_zero (emb V) p (Fact.out : p.Prime).ne_zero
  let e := algebraMap (E V) (B (E V))
  obtain ⟨m,z,hz,eq,hpow,base⟩ := overExt p data.sub hH hg r A ha ht
  have he : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨u,hu,hm,hc,hw,huτ,_⟩ := data.highChart hv m he
  let i := e.comp u
  have hs : little i he = e.comp w := by
    rw [←hw]
    rfl
  have hk : liftK i = liftK (e.comp w) := by
    change e.comp (liftK u) = e.comp (liftK w)
    rw [hc]
  obtain ⟨B',y,hB,tB,tB',hy,hqy⟩ := descendPS he i (e.injective.comp hu)
    hH r ρ hr hr' data.hq z hz (by rw [hs];exact hpow) (by rw [hs,hk];exact base)
  let c := ICv.mp u B'
  have hcP : c ∈ P := (hg _).mpr (ICv.go u hB)
  have hshift : sh ρ τ.toRingHom c = c * ICv.mp u y := by
    have hmap := congrArg (ICv.mp u) hqy
    rw [map_mul] at hmap
    refine Eq.trans ?_ hmap
    apply Units.ext
    ext j k
    exact huτ _
  have heq (x : U I (E V)) (hx : x ∈ P) :
      cj (ICv.mp u y) x.val = cj A x.val := by
    have h := eq x hx
    have h' : ICv.mp e (ICv.mp u y) = z := (mpComp u e _).trans hy
    change cj z (e.mapMatrix x.val) = cj (ICv.mp e A) (e.mapMatrix x.val) at h
    rw [←h',←cjExt,←cjExt] at h
    exact Matrix.ext fun j k => e.injective (congrArg (fun M => M j k) h)
  refine ⟨c,hcP,?_,?_,?_⟩
  · rintro ⟨q,j,k⟩
    cases q
    · exact hm (B'.inv j k)
    · exact hm (B'.val j k)
  · intro x hx
    rw [hshift,cjMul,cjMul]
    exact heq (c⁻¹*x*c) (P.mul_mem (P.mul_mem (P.inv_mem hcP) hx) hcP)
  intro x hx hx'
  have ct := (hg _).mp hx
  rw [←hw] at hx' ⊢
  refine ⟨?_,fracKeep hH r he u B' tB x ct hx'⟩
  have hi := fracKeep hH r he u B'⁻¹ tB' x ct hx'
  rw [map_inv] at hi
  exact hi

end
end LiftE

open DescJ LFD ITw EnvB TMA ResearchSupport.Defs.Ramanujan
set_option maxHeartbeats 9000000 in
theorem HypLocal.descend : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pt := fun {R : Type} [Field R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B) (S : Set (MvPolynomial (Z n) ℤ))
      (G : Subgroup (M B)ˣ) (σ : Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let eqs := fun {R : Type} [Field R] (g : (M R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (pt g) f = 0
    let van := fun f : MvPolynomial (Z n) B => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
    let desc := fun a : M B => (∀ i j, IsSeparable F (a i j)) ∧
      ∀ g : Γ, ∀ i j, a (σ g i) (σ g j) = g (a i j)
    let loc := closure {a : M E | ∃ b, desc b ∧ ∀ i j, a i j = inc (b i j)}
    0 < n → V.comap (algebraMap F B) = v.val →
    (∀ x, x ∈ G ↔ eqs x) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1)^n = 0) → N = ⊥) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ g ∈ V.inertiaSubgroup F, σ g.val = 1) →
    ∀ (H : Subgroup (M E)ˣ) (K K' : Subgroup H),
    (∀ x, x ∈ H ↔ eqs x ∧ x.val ∈ loc) →
    (∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ OE ∧ x.val.inv i j ∈ OE) →
    ∀ (m d : ℕ) (z : H → Z m → D) (a : (M E)ˣ),
    let q := Nat.card κ
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    let inclL := L.subtype.comp OL.subtype
    let emb := fun (x : H) (i : Z m) => D.subtype (z x i)
    0 < d → eqs a →
    ∀ (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
    (∀ x : H,
      let y := a*x.val*a⁻¹
      (∀ i, pt y i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
      (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i)) ∧
      (x ∈ K' ↔ ∀ i, pt y i ∈ OE)) →
    ∃ c : (M E)ˣ, eqs c ∧
      (∃ b : (M E)ˣ, eqs b ∧ (∀ i, pt b i ∈ OE) ∧ c = b*a) ∧
      ∃ hc : ∀ x : (M E)ˣ, (x ∈ H ↔ c*x*c⁻¹ ∈ H),
      ∀ x : H, (x ∈ K' ↔ (⟨c*x.val*c⁻¹, (hc x.val).mp x.property⟩ : H) ∈ K)) := by
  classical
  intro p n hp F _ _ _ B Γ I M Z pt v V S G σ E OE inc D O κ eqs van desc loc
    _ hv hg hvan _ ho hs hi H K K' hH hK m d z a q L OL inclL emb hd ha f h hf
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  change Place F at v
  have : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  have : (vanI (pts G)).IsPrime := primeI hvan
  let k := TMA.B (ZMod p)
  let : Algebra (ZMod p) B := ZMod.algebra _ _
  let ι' : k →ₐ[ZMod p] B := IsAlgClosed.lift
  let ι := ι'.toRingHom
  have hg' : ∀ x, x ∈ G ↔ ICv.good S x := hg
  have hs' : stable G σ := hs
  let H₀ := G.comap (ICv.mp ι)
  have h₀ : ∀ x, x ∈ H₀ ↔ ICv.good S x := pull ι G hg' ι.injective
  have : (vanI (pts H₀)).IsPrime := primeK ι hg' h₀
  let : Algebra B E := (coeV V).toAlgebra
  obtain ⟨P,hP⟩ := ICv.groupE (coeV V) S G hg'
  have hap := (hP a).mpr ha
  have heq : loc = Loc (splitD F I) σ (coeV V) := loc_unfold σ V
  have hH' : ∀ x, x ∈ H ↔ ICv.good S x ∧ x.val ∈ Loc (splitD F I) σ (coeV V) := by
    rw [←heq]
    exact hH
  have dense := rational_dense p ho hg' hs' (v:=v) hv hH' hP
  obtain ⟨r,g,w,τ,data⟩ := construct p (finiteOverB p) ι (v:=v) hv
  let ρ := σ g
  let Φ := sh ρ τ.toRingHom
  have HH (x) : x ∈ H ↔ x ∈ P ∧ (∀ i j, x.val i j ∈ Frac w) ∧ Φ x = x := by
    rw [hH',hP]
    exact and_congr_right fun hx => data.fixed_iff hv ho hg' hs' hi x hx
  have hD : D ≤ ground (coeV V) := by
    apply Subfield.closure_le.mpr
    exact fun _ hx => hx
  have hL : L ≤ Frac w := coverConstants data D hD κ hd
  have hO (t : OL) : inclL t ∈ w.range := data.mem_range (hL t.val.property) t.property
  have hc (x : H) (j) : emb x j ∈ ground (coeV V) := hD (z x j).property
  have gy (x : H) (j) :
      ICv.coord (a*x.val*a⁻¹) j = MvPolynomial.eval₂ inclL (emb x) (f j) := (hf x).1 j
  have gx (x : H) (j) :
      emb x j = MvPolynomial.eval₂ inclL (ICv.coord (a*x.val*a⁻¹)) (h j) := (hf x).2.1 j
  have hy (x) (hx : x ∈ H) (i j : I) : (a*x*a⁻¹).val i j ∈ Frac w := by
    change ICv.coord (a*x*a⁻¹) (true,i,j) ∈ Frac w
    rw [gy ⟨x,hx⟩]
    exact evalIn (Frac w).toSubring inclL (fun t => hL t.val.property)
      _ (fun u => data.base_le (hc _ u)) _
  have hfwd := dense.adRev hap (fun x hx => ((HH x).mp hx).1)
    (fun x hx => ((HH x).mp hx).2.1) hy
  have hr : ∀ x ∈ H₀, rotU ρ x ∈ H₀ := rotRes hs' ι hg' h₀ g
  have hr' : ∀ x ∈ H₀, rotU ρ⁻¹ x ∈ H₀ := by
    unfold ρ
    rw [←map_inv]
    exact rotRes hs' ι hg' h₀ g⁻¹
  have hb : Φ a ∈ P := (hP _).mpr <| rotField ρ (liftK w) h₀ hr _
    (ICv.go τ.toRingHom ((hP _).mp hap))
  have hw (x) (hx : x ∈ w.range) : τ x ∈ w.range := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_,(data.act y).symm⟩
  have ht := dense.shift ρ τ w.range hw inclL hO emb
    (fun x j => data.ground_fix (hc x j)) a hap hb
    (fun x => ((HH _).mp x.property).2.2) f h gy gx
  let A := Φ a * a⁻¹
  have hA : A⁻¹ ∈ P := P.inv_mem (P.mul_mem hb (P.inv_mem hap))
  obtain ⟨T,ft,b,l,recb⟩ := makeRec H₀
  have hbt := shiftedBasis h₀ hP recb A (w:=w) ht
  obtain ⟨b',hb',hbi,hbe,hbf⟩ := LiftE.solve data hv h₀ hP recb ρ hr hr' A⁻¹ hA hbt
  exact finishShift Φ (Frac w) OE hP HH a b' hap hb' hbi hbe hfwd hbf hK
    (fun x => (hf x).2.2)
