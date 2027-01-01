import Mathlib

namespace IW
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private def sh (g : G) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def av {I : Subgroup G} (L : Subgroup I) [Fintype (I ⧸ L)] :
    (G → ℂ) →ₗ[ℂ] (G → ℂ) := ∑ c : I ⧸ L, sh c.out.val

private theorem av_eq {I : Subgroup G} (L : Subgroup I) [Fintype (I ⧸ L)] (f : G → ℂ) :
    av L f = ∑ c : I ⧸ L, sh c.out.val f := by
  rw [av, LinearMap.sum_apply]

private theorem fixed_av {I : Subgroup G} (L : Subgroup I) [Fintype (I ⧸ L)]
    (f : G → ℂ) (hf : ∀ l ∈ L, sh l.val f = f) (i : I) :
    sh i.val (av L f) = av L f := by
  rw [av_eq, map_sum]
  let e : Equiv.Perm (I ⧸ L) := MulAction.toPerm i
  refine (Finset.sum_congr rfl (fun c _ => ?_)).trans
    (Equiv.sum_comp e (fun c : I ⧸ L => sh c.out.val f))
  have he : e c = QuotientGroup.mk (i * c.out) :=
    congrArg e (QuotientGroup.out_eq' c).symm
  obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L (i * c.out)
  rw [he, hl]
  funext x
  have h := congrFun (hf l.val l.property) (x * i.val * c.out.val)
  change f (x * i.val * c.out.val) = f (x * (i.val * c.out.val * l.val.val))
  change f (x * i.val * c.out.val * l.val.val) = _ at h
  simpa only [mul_assoc] using h.symm

theorem corner (I : Subgroup G) (V Y : Submodule ℂ (G → ℂ)) :
    let tr := fun (g : G) (f : G → ℂ) (x : G) => f (x * g)
    let fixed := fun (J : Subgroup G) (f : G → ℂ) => ∀ j ∈ J, tr j f = f
    let stable := fun U : Submodule ℂ (G → ℂ) => ∀ g : G, ∀ f ∈ U, tr g f ∈ U
    let op := fun (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ) (f : G → ℂ) =>
      ∑ i, c i • tr (g i) f
    IsOpen (I : Set G) → IsCompact (I : Set G) → stable V →
    (∀ f, f ∈ Y ↔ f ∈ V ∧ fixed I f) →
    ∀ Z : Submodule ℂ (G → ℂ), Z ≤ Y →
      (∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        (∀ f ∈ Y, op n g c f ∈ Y) → ∀ f ∈ Z, op n g c f ∈ Z) →
      Submodule.span ℂ {u | ∃ g : G, ∃ f ∈ Z, u = tr g f} ⊓ Y = Z := by
  classical
  intro tr fixed stable op hopen hcomp hv hy Z hz hopp
  have gen (g : G) (f : G → ℂ) (hf : f ∈ Z) :
      ∃ J : Subgroup I, IsOpen (J : Set I) ∧
        ∀ L : Subgroup I, L ≤ J → ∀ [Fintype (I ⧸ L)], av L (tr g f) ∈ Z := by
    let J := (I.comap (MulAut.conj g⁻¹).toMonoidHom).comap I.subtype
    have hj : IsOpen (J : Set I) := by
      change IsOpen ((fun i : I => g⁻¹ * i.val * (g⁻¹)⁻¹) ⁻¹' (I : Set G))
      exact hopen.preimage (by fun_prop)
    refine ⟨J,hj,?_⟩
    intro L hL inst
    let e := (Fintype.equivFin (I ⧸ L)).symm
    let w := fun i => (e i).out.val * g
    let d := Fintype.card (I ⧸ L)
    have eq (x : G → ℂ) : op d w (fun _ => 1) x = av L (tr g x) := by
      rw [av_eq]
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans
        (Equiv.sum_comp e (fun c : I ⧸ L => sh c.out.val (tr g x)))
      rw [one_smul]
      funext t
      exact congrArg x (mul_assoc t (e i).out.val g).symm
    rw [← eq]
    refine hopp d w (fun _ => 1) ?_ f hf
    intro x hx
    rw [eq, hy]
    obtain ⟨hxv,hxf⟩ := (hy x).mp hx
    constructor
    · rw [av_eq]
      exact V.sum_mem (fun c _ => hv _ _ (hv g x hxv))
    · intro i hi
      refine fixed_av L (tr g x) ?_ ⟨i,hi⟩
      intro l hl
      have h : g⁻¹ * l.val * g ∈ I := by
        have h' : g⁻¹ * l.val * (g⁻¹)⁻¹ ∈ I := hL hl
        rwa [inv_inv] at h'
      funext t
      have he := congrFun (hxf _ h) (t*g)
      change x (t * l.val * g) = x (t*g)
      change x (t*g*(g⁻¹*l.val*g)) = x (t*g) at he
      simpa only [← mul_assoc, mul_inv_cancel_right] using he
  apply le_antisymm
  · rintro x ⟨hx,hxy⟩
    have aux : ∃ J : Subgroup I, IsOpen (J : Set I) ∧
        ∀ L : Subgroup I, L ≤ J → ∀ [Fintype (I ⧸ L)], av L x ∈ Z := by
      clear hxy
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g,f,hf,rfl⟩ := hx
        exact gen g f hf
      | zero => exact ⟨⊤, isOpen_univ, fun L _ _ => by rw [map_zero]; exact Z.zero_mem⟩
      | add x y _ _ hx hy =>
        obtain ⟨J,hJ,hx⟩ := hx
        obtain ⟨K,hK,hy⟩ := hy
        refine ⟨J ⊓ K, hJ.inter hK, ?_⟩
        intro L hL inst
        rw [map_add]
        exact Z.add_mem (hx L (hL.trans inf_le_left)) (hy L (hL.trans inf_le_right))
      | smul c x _ hx =>
        obtain ⟨J,hJ,hx⟩ := hx
        refine ⟨J,hJ,?_⟩
        intro L hL inst
        rw [map_smul]
        exact Z.smul_mem _ (hx L hL)
    obtain ⟨J,hJ,hxJ⟩ := aux
    letI : CompactSpace I := isCompact_iff_compactSpace.mp hcomp
    have : Finite (I ⧸ J) := J.quotient_finite_of_isOpen hJ
    letI := Fintype.ofFinite (I ⧸ J)
    have hav := hxJ J le_rfl
    have he (c : I ⧸ J) : sh c.out.val x = x := ((hy x).mp hxy).2 _ c.out.property
    rw [av_eq] at hav
    simp only [he, Finset.sum_const, Finset.card_univ] at hav
    have hmem : (Fintype.card (I ⧸ J) : ℂ) • x ∈ Z := by simpa only [Nat.cast_smul_eq_nsmul] using hav
    have hn : (Fintype.card (I ⧸ J) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa only [inv_smul_smul₀ hn] using Z.smul_mem (Fintype.card (I ⧸ J) : ℂ)⁻¹ hmem
  · refine le_inf ?_ hz
    intro x hx
    exact Submodule.subset_span ⟨1,x,hx,by funext t; simp [tr]⟩

end IW
