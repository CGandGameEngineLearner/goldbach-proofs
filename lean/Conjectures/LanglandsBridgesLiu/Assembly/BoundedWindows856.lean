import Conjectures.LanglandsBridgesLiu.Assembly.ModelComparisonRoute
namespace LiuGlobalTransfer
open V4WTDU
set_option maxHeartbeats 70000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 300000

-- L-langlands-bridges-v4-automorphic-bounded-excursion-characters
-- 4fab6ab5a16b6ac630ec472c57a4043a075f84074a394f945572a5bac94778aa
-- The group and inertia argument is adapted from parameterByExcursions.
-- The twisted word computation is adapted from V4WTDU.trace_pipeline_untwist.
theorem windowsOfBounded (hi : BoundedCharacters) : DeskCurrent3 := by
  classical
  have hr := reconstructBounded
  unfold BoundedReconstruction at hr
  unfold BoundedCharacters at hi
  unfold DeskCurrent3
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK
    A rat tr span f N U sub ne inv left smooth adm fin z packets M₁ coord₁ inertia fr perm X₁ regular
  obtain ⟨t₀,trace,B₁,eigen,tor,fd,coeff₀,cont,itr,cons,mul,reindex,words,sat⟩ :=
    hi p l n r F k ι S w u D h G L d V σ τ
      hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK
      f N sub ne inv left smooth adm fin z packets
  let ram := fun v : U => {g : Γ | ∃ a ∈ (V v.val).inertiaSubgroup F, a.val = g}
  let frob := fun v : U => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F, a.val = g ∧
    ∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  obtain ⟨W₀,hw⟩ := AC.weilGroup p F
  have ew : ∀ g : Γ, g ∈ W₀ ↔ g ∈ W := fun g => Set.ext_iff.mp hw g
  have gw : geom ⊆ (W₀ : Set Γ) := by
    intro g hg
    exact (ew g).mpr ⟨0,Or.inl (fun x hx => by simpa using hg x hx)⟩
  have opt : IsOpen (τ.ker : Set Γ) := by
    have e : τ.ker = σ.ker := by ext g; exact (equiv g).1.symm
    rw [e]
    exact op
  have frobW (v:P) (g:(V v).decompositionSubgroup F)
      (hg:∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) : g.val ∈ W := by
    have hmem (x : B) : g.val x ∈ V v ↔ x ∈ V v := by
      constructor
      · intro hx
        have hh : (g⁻¹).val (g.val x) ∈ V v := (g⁻¹ • (⟨_,hx⟩ : V v)).property
        simpa using hh
      · intro hx
        exact (g • (⟨x,hx⟩ : V v)).property
    obtain ⟨m,_,_,degm⟩ := (DG.cheb (ZMod p) F).2.2 v g.val
      ⟨V v,hv v,hmem,by
        intro x hx
        have hh := hg ⟨_,(hmem x).mpr hx⟩
        change (V v).valuation ((g⁻¹).val (g.val x) - (g.val x)^q v) < 1 at hh
        rw [← neg_sub,Valuation.map_neg] at hh
        simpa [q] using hh⟩
    rw [Nat.card_eq_fintype_card,ZMod.card] at degm
    refine ⟨m,Or.inr ?_⟩
    intro x hx
    have e := congrArg (fun y => g.val.symm y) (degm x hx)
    change g.val.symm x = x ^ (p ^ m)
    simpa using e.symm
  have goodW (v : U) : frob v ⊆ (W₀ : Set Γ) ∧ ram v ⊆ (W₀ : Set Γ) ∧
      ram v ⊆ (τ.ker : Set Γ) := by
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨a,rfl,h⟩
      exact (ew _).mpr (frobW _ a h)
    · rintro _ ⟨a,ha,rfl⟩
      exact gw (WP.inertiaGeom p F _ ⟨a,ha⟩)
    · rintro _ ⟨a,ha,rfl⟩
      exact (equiv _).1.mp (v.property.2.1 a ha)
  have sm (m:ℕ) (y:Fin m → Γ) (h:m ≤ n^2 + 2 ∧ ∀ i, y i ∈ W₀) :
      m ≤ n^2 + 2 ∧ ∀ i,y i ∈ W := ⟨h.1,fun i => (ew _).mp (h.2 i)⟩
  obtain ⟨ρ,cy,ct,⟨B₂,fd₂,coeff⟩,trρ,evρ,inert,localJ,ss⟩ :=
    hr Γ U l n r k L τ W₀ geom ram frob u (fun v => z v.val) t₀ trace B₁ hn
      (by simpa only [Subtype.forall] using lm.1)
      (by simpa only [Subtype.forall] using lm.2.1)
      lm.2.2.1 (by
        intro g x
        obtain ⟨y,hy,h⟩ := (equiv g).2.2.1 x.val x.property
        exact ⟨⟨y,hy⟩,h⟩) opt gw goodW tor fd
      (fun g hg => coeff₀ g ((ew _).mp hg)) (fun g hg => cont g ((ew _).mp hg))
      (fun v g hg a ha => itr v g hg a ((ew _).mp ha)) eigen
      (fun m y h => cons m y (sm m y h)) (fun m y h => mul m y (sm m y h))
      (fun m y h => reindex m y (sm m y h)) (fun m y h => words m y (sm m y h)) sat
  let pm := pmMat (k := k) τ
  have hρ_one : (ρ 1).val.val = 1 := by
    have h1 := cy 1 W₀.one_mem 1 W₀.one_mem
    rw [mul_one] at h1
    have hact1 : act 1 (ρ 1).val.val = (ρ 1).val.val := actMat_one_g τ _
    change (ρ 1).val.val = (ρ 1).val.val * act 1 (ρ 1).val.val at h1
    rw [hact1] at h1
    have h2 := congrArg (fun M => (ρ 1).val.inv * M) h1
    rw [← mul_assoc, (ρ 1).val.inv_val, one_mul] at h2
    exact h2.symm
  refine ⟨t₀,trace,B₁,tor,fd,coeff₀,cont,itr,?_⟩
  intro m y hy
  have hy₀ : ∀ i, y i ∈ W₀ := fun i => (ew _).mpr (hy i)
  refine ⟨fun i => ρ (y i), ?_, ?_⟩
  · intro w hw
    clear hw
    have hword : (w.map (fun i => (ρ (y i)).val.val * pm (y i))).prod =
        (ρ ((w.map y).prod)).val.val * pm ((w.map y).prod) ∧
        (w.map y).prod ∈ W₀ := by
      induction w with
      | nil =>
        refine ⟨?_, W₀.one_mem⟩
        simp only [List.map_nil, List.prod_nil, hρ_one, one_mul]
        exact (pmMat_one τ).symm
      | cons i ws ih =>
        rcases ih with ⟨ih_eq, ih_mem⟩
        refine ⟨?_, W₀.mul_mem (hy₀ i) ih_mem⟩
        simp only [List.map_cons, List.prod_cons]
        rw [ih_eq]
        change ((ρ (y i)).val.val * pmMat τ (y i)) *
            ((ρ ((ws.map y).prod)).val.val * pmMat τ ((ws.map y).prod)) =
          (ρ (y i * (ws.map y).prod)).val.val * pmMat τ (y i * (ws.map y).prod)
        rw [cy (y i) (hy₀ i) ((ws.map y).prod) ih_mem, pmMat_mul]
        calc ((ρ (y i)).val.val * pmMat τ (y i)) *
                ((ρ ((ws.map y).prod)).val.val * pmMat τ ((ws.map y).prod))
            = (ρ (y i)).val.val * (pmMat τ (y i) * (ρ ((ws.map y).prod)).val.val) *
                pmMat τ ((ws.map y).prod) := by simp only [mul_assoc]
          _ = (ρ (y i)).val.val * (actMat τ (y i) (ρ ((ws.map y).prod)).val.val *
                pmMat τ (y i)) * pmMat τ ((ws.map y).prod) := by rw [← actMat_mul_pm]
          _ = (ρ (y i)).val.val * act (y i) (ρ ((ws.map y).prod)).val.val *
                (pmMat τ (y i) * pmMat τ ((ws.map y).prod)) := by simp only [act, actMat, mul_assoc]; rfl
    exact (congrArg Matrix.trace hword.1).trans (trρ _ hword.2)
  · intro i v hfr f₀ hf
    have he := evρ 1 (fun _ => y i) ⟨by omega, fun _ => hy₀ i⟩ (by omega) f₀ hf
    exact he.symm.trans (sat v (y i) hfr f₀ hf)

theorem bothOfBounded (a : DeskCurrent1) (hi : BoundedCharacters) (r : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished a (windowsOfBounded hi) r

theorem bothOfComparisonBounded (cmp : DeskComparison) (hi : BoundedCharacters)
    (r : DeskRootedTask) : DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromComparison cmp (windowsOfBounded hi) r

#print axioms windowsOfBounded
#print axioms bothOfBounded
#print axioms bothOfComparisonBounded
end LiuGlobalTransfer
