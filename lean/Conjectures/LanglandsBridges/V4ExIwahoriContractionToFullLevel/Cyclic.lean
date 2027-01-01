import Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel.CyclicSeed
import Conjectures.LanglandsBridges.V4ExIwahoriContractionToFullLevel.CyclicAvg

theorem IW.cyclic : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (B K I : Subgroup G) (χ : B →* ℂˣ) (a : B)
      (V Y : Submodule ℂ (G → ℂ)),
    let tr := fun (g : G) (f : G → ℂ) (x : G) => f (x * g)
    let fixed := fun (J : Subgroup G) (f : G → ℂ) => ∀ j ∈ J, tr j f = f
    let stable := fun U : Submodule ℂ (G → ℂ) => ∀ g : G, ∀ f ∈ U, tr g f ∈ U
    let op := fun (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ) (f : G → ℂ) =>
      ∑ i, c i • tr (g i) f
    let simpleCorner := ∀ Z : Submodule ℂ (G → ℂ), Z ≤ Y → Z ≠ ⊥ →
      (∀ (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ),
        (∀ f ∈ Y, op n g c f ∈ Y) → ∀ f ∈ Z, op n g c f ∈ Z) → Z = Y
    let simpleInd := ∀ U : Submodule ℂ (G → ℂ), U ≤ V → U ≠ ⊥ → stable U → U = V
    I ≤ K → IsOpen (I : Set G) → IsCompact (I : Set G) →
    IsOpen (K : Set G) → IsCompact (K : Set G) →
    (∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val) →
    (∀ b : B, b.val ∈ K → χ b = 1) →
    (∀ L : Subgroup G, L ≤ K → IsOpen (L : Set G) →
      ∃ n : ℕ, ∀ i : I, ∃ b : B, ∃ l : L, χ b = 1 ∧
        a.val ^ n * i.val * (a.val ^ n)⁻¹ = b.val * l.val) →
    (∀ f, f ∈ V ↔ ((∀ b : B, ∀ x, f (b.val * x) = (χ b : ℂ) * f x) ∧
      ∃ L : Subgroup G, IsOpen (L : Set G) ∧ fixed L f)) →
    (∀ f, f ∈ Y ↔ f ∈ V ∧ fixed I f) →
    stable V →
    (∃ e ∈ Y, (∀ b : B, ∀ i : I, e (b.val * i.val) = (χ b : ℂ)) ∧
      (∀ x, e x ≠ 0 → ∃ b : B, ∃ i : I, x = b.val * i.val) ∧
      Submodule.span ℂ (Set.range fun g => tr g e) = V)) := by
  classical
  intro G _ _ _ _ B K I χ a V Y tr fixed stable op simpleCorner simpleInd
  intro hIK hIo hIc hKo hKc hBK hχ hcon hV hY hstable
  obtain ⟨e,ep,hs,he,ei⟩ := IW.seed B K I χ hIK hχ
  have hi : fixed I e := fun i h => funext (ei ⟨i,h⟩)
  have em : e ∈ V := (hV e).mpr ⟨he,I,hIo,hi⟩
  refine ⟨e,(hY e).mpr ⟨em,hi⟩,ep,hs,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hstable g e em
  intro f hf
  obtain ⟨hfe,L,hLo,hl⟩ := (hV f).mp hf
  obtain ⟨P,hPK,hPo,hfP⟩ := IW.shrink K hKo hKc f L hLo
    (fun j hj x => congrFun (hl j hj) x)
  obtain ⟨n,hn⟩ := hcon P hPK hPo
  let t := a ^ n
  let γ : K →* G := (MulAut.conj t.val⁻¹).toMonoidHom.comp K.subtype
  let J := I.comap γ
  have cont : Continuous γ := by
    change Continuous fun y : K => t.val⁻¹ * y.val * (t.val⁻¹)⁻¹
    fun_prop
  have ho : IsOpen (J : Set K) := hIo.preimage cont
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have : Finite (K ⧸ J) := J.quotient_finite_of_isOpen ho
  have et : e t.val = χ t := by simpa using ep t 1
  refine IW.average K B χ hBK f e t.val hfe he J ?_ (by rw [et]; exact (χ t).ne_zero) ?_
  swap
  · intro x hx
    obtain ⟨b,i,hbi⟩ := hs _ hx
    obtain ⟨c,l,hc,hc'⟩ := hn i
    change t.val * i.val * t.val⁻¹ = c.val*l.val at hc'
    let d := b*t⁻¹*c
    have ex : x.val = d.val*l.val := by
      change x.val = (b.val*t.val⁻¹*c.val)*l.val
      rw [mul_assoc,← hc',← mul_assoc,← mul_assoc,inv_mul_cancel_right,← hbi,mul_inv_cancel_right]
    have hdK : d.val ∈ K := by
      have h : d.val = x.val * l.val⁻¹ := by rw [ex,mul_inv_cancel_right]
      rw [h]
      exact K.mul_mem x.property (K.inv_mem (hPK l.property))
    have hd := hχ d hdK
    unfold d at hd
    rw [map_mul,map_mul,map_inv,hc,mul_one,mul_inv_eq_one] at hd
    refine ⟨by rw [hbi,ep,hd,et],?_⟩
    intro y
    rw [ex,mul_assoc,hfe,hχ _ hdK,Units.val_one,one_mul,hfP]
  · intro x y hxy
    have hm : t.val⁻¹*(x.val⁻¹*y.val)*t.val ∈ I := by
      change t.val⁻¹*(x.val⁻¹*y.val)*(t.val⁻¹)⁻¹ ∈ I at hxy
      rwa [inv_inv] at hxy
    have h := ei ⟨_,hm⟩ (x.val*t.val)
    change e (x.val*t.val*(t.val⁻¹*(x.val⁻¹*y.val)*t.val)) = _ at h
    rw [show x.val*t.val*(t.val⁻¹*(x.val⁻¹*y.val)*t.val) = y.val*t.val by group] at h
    exact h.symm
