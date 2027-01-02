import Conjectures.LanglandsBridges.DanusCentralLabelCorrection

noncomputable section
namespace Liuxiv.SpectralRestrictionLift

variable {Γ E D Q A : Type} [Group Γ] [Group E] [Group D] [CommGroup Q] [Group A]
    [TopologicalSpace Γ] [TopologicalSpace E] [TopologicalSpace Q] [IsTopologicalGroup E]
    (α : Γ →* MulAut E) (β : Γ →* MulAut Q) (γ : Γ →* MulAut D)
    (j : Q →* E) (p : E →* D) (a : E →* A)

def Good (t : Γ → E) : Prop :=
  Continuous t ∧ (∀ g h, t (g*h) = t g * α g (t h)) ∧ Set.Finite (Set.range (a ∘ t))

def change (e : E) (t : Γ → E) (g : Γ) := e * t g * (α g e)⁻¹

def Twist (z : Γ → Q) : Prop :=
  Continuous z ∧ Set.Finite (Set.range z) ∧ ∀ g h, z (g*h) = z g * β g (z h)

private lemma good_change {Γ E A : Type} [Group Γ] [Group E] [Group A]
    [TopologicalSpace Γ] [TopologicalSpace E] [IsTopologicalGroup E]
    (α : Γ →* MulAut E) (a : E →* A)
    (orbit : ∀ e, Continuous (fun g => α g e) ∧ Set.Finite (Set.range (fun g => α g e)))
    (e : E) {t : Γ → E} (ht : Good α a t) :
    Good α a (change α e t) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (continuous_const.mul ht.1).mul (orbit e).1.inv
  · intro g h
    simp only [change, ht.2.1 g h, map_mul, map_inv]
    simp [mul_assoc]
  · have hfin : ((Set.range (a ∘ t)) ×ˢ (Set.range (fun g => α g e))).Finite :=
      ht.2.2.prod (orbit e).2
    have himg : ((fun xy : A × E => a e * xy.1 * (a xy.2)⁻¹) ''
        ((Set.range (a ∘ t)) ×ˢ (Set.range (fun g => α g e)))).Finite :=
      hfin.image _
    refine himg.subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨(a (t g), α g e), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, ?_⟩
    simp [change, map_mul, map_inv]

private lemma finite_range_of_finite_ker {Γ Q A : Type} [Group Q] [Group A]
    (f : Q →* A) (hker : Set.Finite (f.ker : Set Q))
    (z : Γ → Q) (himg : Set.Finite (Set.range (f ∘ z))) :
    Set.Finite (Set.range z) := by
  have hfib : ∀ y ∈ Set.range (f ∘ z), Set.Finite (f ⁻¹' {y}) := by
    rintro y ⟨g₀, rfl⟩
    have hsub : f ⁻¹' {f (z g₀)} ⊆ (fun q => z g₀ * q) '' (f.ker : Set Q) := by
      intro q hq
      refine ⟨(z g₀)⁻¹ * q, ?_, mul_inv_cancel_left (z g₀) q⟩
      show f ((z g₀)⁻¹ * q) = 1
      rw [map_mul, map_inv, show f q = f (z g₀) from hq, inv_mul_cancel]
    exact (hker.image _).subset hsub
  have hunion : (⋃ y ∈ Set.range (f ∘ z), f ⁻¹' {y}).Finite := himg.biUnion hfib
  refine hunion.subset ?_
  rintro _ ⟨g, rfl⟩
  exact Set.mem_biUnion ⟨g, rfl⟩ rfl

theorem restriction {k M N Λ : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N]
    (emb : Topology.IsEmbedding j) (ker : j.range = p.ker)
    (central : ∀ q x, Commute (j q) x) (ej : ∀ g q, j (β g q) = α g (j q))
    (ep : ∀ g x, p (α g x) = γ g (p x)) (sur : Function.Surjective p)
    (finiteKer : Set.Finite ((a.comp j).ker : Set Q))
    (orbit : ∀ e, Continuous (fun g => α g e) ∧ Set.Finite (Set.range (fun g => α g e)))
    (s : Γ → E) (hs : Good α a s)
    (label : (Γ → D) → Λ)
    (cls : ∀ u v, label u = label v ↔ ∃ d : D, ∀ g, u g = d * v g * (γ g d)⁻¹)
    (V : (Γ → E) → Submodule k M) (W : Λ → Submodule k N)
    (L : Submodule k M) (r : M →ₗ[k] N)
    (indep : iSupIndep W) (conj : ∀ e t, V (change α e t) = V t)
    (project : ∀ t, Good α a t → (V t).map r ≤ W (label (p ∘ t)))
    (move : ∀ z, Twist β z → ∃ T : M ≃ₗ[k] M,
      (∀ x, r (T x) = r x) ∧ (∀ x ∈ L, T x ∈ L) ∧
      ∀ t, Good α a t → ∀ x ∈ V t, T x ∈ V (fun g => j (z g) * t g)) :
    (∀ t, Good α a t → label (p ∘ s) = label (p ∘ t) →
      ∃ e : E, Good α a (change α e t) ∧
        ∃! z : Γ → Q, Twist β z ∧ ∀ g, s g = j (z g) * change α e t g) ∧
    (V s ⊓ L).map r = W (label (p ∘ s)) ⊓
      (⨆ t : {t : Γ → E // Good α a t}, V t.val ⊓ L).map r := by
  classical
  have hpart1 : ∀ t, Good α a t → label (p ∘ s) = label (p ∘ t) →
      ∃ e : E, Good α a (change α e t) ∧
        ∃! z : Γ → Q, Twist β z ∧ ∀ g, s g = j (z g) * change α e t g := by
    intro t ht hlab
    rcases (cls (p ∘ s) (p ∘ t)).mp hlab with ⟨d, hd⟩
    rcases sur d with ⟨e, he⟩
    have ht' : Good α a (change α e t) := good_change α a orbit e ht
    have hmem : ∀ g : Γ, s g * (change α e t g)⁻¹ ∈ j.range := by
      intro g
      rw [ker, MonoidHom.mem_ker, map_mul, map_inv]
      have hp : p (change α e t g) = p (s g) := by
        simp only [change, map_mul, map_inv, he, ep]
        exact (hd g).symm
      rw [hp, mul_inv_cancel]
    choose z hz using hmem
    have hmul : ∀ g, s g = j (z g) * change α e t g := by
      intro g
      rw [hz g, inv_mul_cancel_right]
    have hcont_z : Continuous z := by
      rw [emb.continuous_iff]
      have hcomp : j ∘ z = fun g => s g * (change α e t g)⁻¹ := funext hz
      rw [hcomp]
      exact hs.1.mul ht'.1.inv
    have hfin_z : Set.Finite (Set.range z) := by
      refine finite_range_of_finite_ker (a.comp j) finiteKer z ?_
      have hprod : ((Set.range (a ∘ s)) ×ˢ (Set.range (a ∘ change α e t))).Finite :=
        hs.2.2.prod ht'.2.2
      refine (hprod.image (fun xy : A × A => xy.1 * xy.2⁻¹)).subset ?_
      rintro _ ⟨g, rfl⟩
      refine ⟨(a (s g), a (change α e t g)), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, ?_⟩
      change a (s g) * (a (change α e t g))⁻¹ = a (j (z g))
      rw [hz g, map_mul, map_inv]
    have hcoc_z : ∀ g h, z (g * h) = z g * β g (z h) := by
      intro g h
      apply emb.injective
      apply mul_right_cancel (b := change α e t (g * h))
      rw [← hmul (g * h), hs.2.1 g h, hmul g, hmul h, map_mul, ← ej g (z h), ht'.2.1 g h,
        map_mul]
      have hcomm : change α e t g * j (β g (z h)) = j (β g (z h)) * change α e t g :=
        (central (β g (z h)) (change α e t g)).symm.eq
      calc j (z g) * change α e t g * (j (β g (z h)) * α g (change α e t h))
          = j (z g) * (change α e t g * j (β g (z h))) * α g (change α e t h) := by
            simp [mul_assoc]
        _ = j (z g) * (j (β g (z h)) * change α e t g) * α g (change α e t h) := by
            rw [hcomm]
        _ = j (z g) * j (β g (z h)) * (change α e t g * α g (change α e t h)) := by
            simp [mul_assoc]
    refine ⟨e, ht', z, ⟨⟨hcont_z, hfin_z, hcoc_z⟩, hmul⟩, ?_⟩
    rintro z' ⟨_, hmul'⟩
    ext g
    apply emb.injective
    apply mul_right_cancel (b := change α e t g)
    rw [← hmul' g, ← hmul g]
  refine ⟨hpart1, le_antisymm ?_ ?_⟩
  · refine le_inf ?_ ?_
    · exact (Submodule.map_mono inf_le_left).trans (project s hs)
    · exact Submodule.map_mono (le_iSup (fun t : {t : Γ → E // Good α a t} => V t.val ⊓ L) ⟨s, hs⟩)
  · rintro y ⟨hyW, hyMap⟩
    rcases hyMap with ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_iSup_iff_exists_finsupp] at hx
    rcases hx with ⟨c, hc_mem, rfl⟩
    let S := c.support
    let Seq := S.filter (fun t => label (p ∘ t.val) = label (p ∘ s))
    let Sne := S.filter (fun t => label (p ∘ t.val) ≠ label (p ∘ s))
    have hsplit : (Finsupp.sum c fun _ x => x) = (∑ t ∈ Seq, c t) + (∑ t ∈ Sne, c t) := by
      rw [Finsupp.sum]
      exact (Finset.sum_filter_add_sum_filter_not S
        (fun t => label (p ∘ t.val) = label (p ∘ s)) (fun t => c t)).symm
    have hreq : r (∑ t ∈ Seq, c t) ∈ W (label (p ∘ s)) := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun t ht => ?_
      have hlab : label (p ∘ t.val) = label (p ∘ s) := (Finset.mem_filter.mp ht).2
      have hmem : r (c t) ∈ (V t.val).map r := ⟨c t, (hc_mem t).1, rfl⟩
      rw [← hlab]
      exact project t.val t.2 hmem
    have hrne_in_W : r (∑ t ∈ Sne, c t) ∈ W (label (p ∘ s)) := by
      have heq : r (∑ t ∈ Sne, c t) = r (Finsupp.sum c fun _ x => x) - r (∑ t ∈ Seq, c t) := by
        rw [hsplit, map_add, add_sub_cancel_left]
      rw [heq]
      exact (W (label (p ∘ s))).sub_mem hyW hreq
    have hrne_in_other : r (∑ t ∈ Sne, c t) ∈ ⨆ l ≠ label (p ∘ s), W l := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun t ht => ?_
      have hne : label (p ∘ t.val) ≠ label (p ∘ s) := (Finset.mem_filter.mp ht).2
      have hmem : r (c t) ∈ W (label (p ∘ t.val)) :=
        project t.val t.2 ⟨c t, (hc_mem t).1, rfl⟩
      exact Submodule.mem_iSup_of_mem (label (p ∘ t.val)) (Submodule.mem_iSup_of_mem hne hmem)
    have hdisj : Disjoint (W (label (p ∘ s))) (⨆ l ≠ label (p ∘ s), W l) :=
      indep (label (p ∘ s))
    have hrne_zero : r (∑ t ∈ Sne, c t) = 0 :=
      Submodule.disjoint_def.mp hdisj _ hrne_in_W hrne_in_other
    have hmain : r (Finsupp.sum c fun _ x => x) = ∑ t ∈ Seq, r (c t) := by
      calc r (Finsupp.sum c fun _ x => x)
          = r ((∑ t ∈ Seq, c t) + (∑ t ∈ Sne, c t)) := congrArg r hsplit
        _ = r (∑ t ∈ Seq, c t) + r (∑ t ∈ Sne, c t) := map_add r _ _
        _ = r (∑ t ∈ Seq, c t) := by rw [hrne_zero, add_zero]
        _ = ∑ t ∈ Seq, r (c t) := map_sum r _ _
    rw [hmain]
    refine Submodule.sum_mem _ fun t ht => ?_
    have hlab : label (p ∘ s) = label (p ∘ t.val) := (Finset.mem_filter.mp ht).2.symm
    rcases hpart1 t.val t.2 hlab with ⟨e, ht', z, ⟨hz, hmul⟩, _⟩
    rcases move z hz with ⟨T, hTr, hTL, hTV⟩
    have hct_V : c t ∈ V (change α e t.val) := by
      rw [conj e t.val]
      exact (hc_mem t).1
    have hTct_V : T (c t) ∈ V s := by
      have hfun : (fun g => j (z g) * change α e t.val g) = s := funext (fun g => (hmul g).symm)
      rw [← hfun]
      exact hTV (change α e t.val) ht' (c t) hct_V
    have hTct_L : T (c t) ∈ L := hTL (c t) (hc_mem t).2
    exact ⟨T (c t), ⟨hTct_V, hTct_L⟩, hTr (c t)⟩

end Liuxiv.SpectralRestrictionLift
