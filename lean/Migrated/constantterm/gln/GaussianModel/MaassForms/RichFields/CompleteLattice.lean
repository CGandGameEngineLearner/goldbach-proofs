-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Flag.CompleteLattice
import GaussianModel.Foundations.Classes.PartialEmbeddings
import GaussianModel.MaassForms.RichFields.Basic

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {I : Sort*} {J T : Type*}

section Ranked
variable [Ranked L] [Complete L] [Ranked L'] [Complete L']

instance completeLatticeSub : CompleteLattice (L.Sub ι) where
  __ := (inferInstance : Lattice (L.Sub ι))
  __ := (inferInstance : BoundedOrder (L.Sub ι))
  sSup s := GaussianFoundations.Flag.lub fun X : s => X.1
  sInf s := GaussianFoundations.Flag.glb fun X : s => X.1
  isLUB_sSup s := ⟨fun X m => GaussianFoundations.Flag.le_lub (fun X : s => X.1) ⟨X, m⟩, fun _ h => GaussianFoundations.Flag.lub_le fun X => h X.2⟩
  isGLB_sInf s := ⟨fun X m => GaussianFoundations.Flag.glb_le (fun X : s => X.1) ⟨X, m⟩, fun _ h => GaussianFoundations.Flag.le_glb fun X => h X.2⟩

theorem tendsto_finsetSup (X : J → L.Sub ι) : Tendsto (fun s : Finset J => s.sup X) atTop (𝓝 (⨆ j, X j)) :=
  le_antisymm (GaussianFoundations.Flag.lub_le (le_iSup X)) (iSup_le (GaussianFoundations.Flag.le_lub X)) ▸ GaussianFoundations.Flag.tendsto_lub X
theorem tendsto_finsetInf (X : J → L.Sub ι) : Tendsto (fun s : Finset J => s.inf X) atTop (𝓝 (⨅ j, X j)) :=
  le_antisymm (le_iInf (GaussianFoundations.Flag.glb_le X)) (GaussianFoundations.Flag.le_glb (iInf_le X)) ▸ GaussianFoundations.Flag.tendsto_finset_inf_glb X

variable {X : I → L.Sub ι} {A : L.Sub ι} {p : L.Sub ι → Prop} {c ε : ℝ}

private theorem sups (X : I → L.Sub ι) : Tendsto (fun s : Finset (PLift I) => s.sup fun i => X i.down) atTop (𝓝 (⨆ i, X i)) :=
  iSup_plift_down X ▸ tendsto_finsetSup _
private theorem infs (X : I → L.Sub ι) : Tendsto (fun s : Finset (PLift I) => s.inf fun i => X i.down) atTop (𝓝 (⨅ i, X i)) :=
  iInf_plift_down X ▸ tendsto_finsetInf _

theorem tendsto_iSup_of_eventually {l : Filter T} {Y : T → L.Sub ι} (h : ∀ i, ∀ᶠ t in l, X i ≤ Y t)
    (h' : ∀ᶠ t in l, Y t ≤ ⨆ i, X i) : Tendsto Y l (𝓝 (⨆ i, X i)) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 (sups X) ε e).exists
  filter_upwards [h', s.eventually_all.2 fun i _ => h i.down] with t a b
  rw [dist_of_le ((Finset.sup_le b).trans a)] at hs
  rw [dist_of_le a]; linarith [rk_mono (Finset.sup_le b)]

theorem tendsto_iInf_of_eventually {l : Filter T} {Y : T → L.Sub ι} (h : ∀ i, ∀ᶠ t in l, Y t ≤ X i)
    (h' : ∀ᶠ t in l, ⨅ i, X i ≤ Y t) : Tendsto Y l (𝓝 (⨅ i, X i)) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 (infs X) ε e).exists
  filter_upwards [h', s.eventually_all.2 fun i _ => h i.down] with t a b
  rw [dist_comm, dist_of_le (a.trans (Finset.le_inf b))] at hs
  rw [dist_comm, dist_of_le a]; linarith [rk_mono (Finset.le_inf b)]

theorem tendsto_iSup_of_monotone [Preorder J] {X : J → L.Sub ι} (h : Monotone X) : Tendsto X atTop (𝓝 (⨆ j, X j)) :=
  tendsto_iSup_of_eventually (fun j => (eventually_ge_atTop j).mono fun _ l => h l) (.of_forall (le_iSup X))
theorem tendsto_iInf_of_antitone [Preorder J] {X : J → L.Sub ι} (h : Antitone X) : Tendsto X atTop (𝓝 (⨅ j, X j)) :=
  tendsto_iInf_of_eventually (fun j => (eventually_ge_atTop j).mono fun _ l => h l) (.of_forall (iInf_le X))

theorem exists_finsetInf_near (X : J → L.Sub ι) (e : 0 < ε) : ∃ s : Finset J, dist (s.inf X) (⨅ j, X j) < ε :=
  (Metric.tendsto_nhds.1 (tendsto_finsetInf X) ε e).exists

theorem iSup_of_closed (c : IsClosed {A | p A}) (bot : p ⊥) (sup : ∀ A B, p A → p B → p (A ⊔ B)) (h : ∀ i, p (X i)) : p (⨆ i, X i) :=
  c.mem_of_tendsto (sups X) (.of_forall fun _ => Finset.sup_induction (p := p) bot (fun A a B => sup A B a) fun _ _ => h _)
theorem iInf_of_closed (c : IsClosed {A | p A}) (top : p ⊤) (inf : ∀ A B, p A → p B → p (A ⊓ B)) (h : ∀ i, p (X i)) : p (⨅ i, X i) :=
  c.mem_of_tendsto (infs X) (.of_forall fun _ => Finset.inf_induction (p := p) top (fun A a B => inf A B a) fun _ _ => h _)

theorem _root_.GaussianFoundations.Class.Closed.iSup_mem {P : Class L} (c : P.Closed) (h : ∀ i, P (X i)) : P (⨆ i, X i) :=
  iSup_of_closed (c ι) P.bot (fun _ _ => P.sup) h
theorem _root_.GaussianFoundations.Class.Closed.iInf_mem {P : Class L} (c : P.Closed) (h : ∀ i, P (X i)) : P (⨅ i, X i) :=
  iInf_of_closed (c ι) P.top (fun _ _ => P.inf) h

theorem apply_iSup_of_class (P : Class L) {f : L.Sub ι → L'.Sub κ} (c : ContinuousWithinAt f {A | P A} (⨆ i, X i)) (bot : f ⊥ = ⊥)
    (sup : ∀ A B, P A → P B → f (A ⊔ B) = f A ⊔ f B) (h : ∀ i, P (X i)) : f (⨆ i, X i) = ⨆ i, f (X i) := by
  refine tendsto_nhds_unique (c.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨sups X, .of_forall fun s => P.finsetSup fun _ _ => h _⟩))
    ((sups _).congr fun s => ?_)
  induction s using Finset.cons_induction with
  | empty => exact bot.symm
  | cons i s _ e => simp [e, sup _ _ (h _) (P.finsetSup fun _ _ => h _)]

theorem apply_iInf_of_class (P : Class L) {f : L.Sub ι → L'.Sub κ} (c : ContinuousWithinAt f {A | P A} (⨅ i, X i)) (top : f ⊤ = ⊤)
    (inf : ∀ A B, P A → P B → f (A ⊓ B) = f A ⊓ f B) (h : ∀ i, P (X i)) : f (⨅ i, X i) = ⨅ i, f (X i) := by
  refine tendsto_nhds_unique (c.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨infs X, .of_forall fun s => P.finsetInf fun _ _ => h _⟩))
    ((infs _).congr fun s => ?_)
  induction s using Finset.cons_induction with
  | empty => exact top.symm
  | cons i s _ e => simp [e, inf _ _ (h _) (P.finsetInf fun _ _ => h _)]

section Directed
variable [Nonempty I]

theorem iSup_of_directed (d : Directed (· ≤ ·) X) (c : IsClosed {A | p A}) (h : ∀ i, p (X i)) : p (⨆ i, X i) := by
  have : IsDirectedOrder (Set.range X) := ⟨d.directedOn_range.directed_val⟩
  exact c.mem_of_tendsto (iSup_range' id X ▸ tendsto_iSup_of_monotone (X := fun A : Set.range X => A.1) fun _ _ l => l)
    (.of_forall fun ⟨_, i, e⟩ => e ▸ h i)

theorem iInf_of_directed (d : Directed (· ≥ ·) X) (c : IsClosed {A | p A}) (h : ∀ i, p (X i)) : p (⨅ i, X i) := by
  have : IsCodirectedOrder (Set.range X) := ⟨d.directedOn_range.directed_val⟩
  exact c.mem_of_tendsto (tendsto_iInf_of_eventually (l := atBot) (Y := fun A : Set.range X => A.1)
    (fun i => eventually_le_atBot (⟨X i, i, rfl⟩ : Set.range X)) (.of_forall fun A => sInf_le A.2)) (.of_forall fun ⟨_, i, e⟩ => e ▸ h i)

theorem rk_iSup_le (d : Directed (· ≤ ·) X) (h : ∀ i, rk (X i) ≤ c) : rk (⨆ i, X i) ≤ c :=
  iSup_of_directed (p := (rk · ≤ c)) d (isClosed_le continuous_rk continuous_const) h
theorem le_rk_iInf (d : Directed (· ≥ ·) X) (h : ∀ i, c ≤ rk (X i)) : c ≤ rk (⨅ i, X i) :=
  iInf_of_directed (p := (c ≤ rk ·)) d (isClosed_le continuous_const continuous_rk) h
theorem excess_iSup_le₂ (d : Directed (· ≤ ·) X) (h : ∀ i, exc (X i) A ≤ c) : exc (⨆ i, X i) A ≤ c :=
  iSup_of_directed (p := (exc · A ≤ c)) d (isClosed_le (by fun_prop) continuous_const) h
theorem apply_iSup_of_directed [ConditionallyCompleteLattice T] [TopologicalSpace T] [OrderClosedTopology T] {f : L.Sub ι → T}
    (d : Directed (· ≤ ·) X) (m : Monotone f) (c : Continuous f) : f (⨆ i, X i) = ⨆ i, f (X i) :=
  (IsLUB.ciSup_eq ⟨Set.forall_mem_range.2 fun i => m (le_iSup X i), fun b h =>
    iSup_of_directed (p := (f · ≤ b)) d (isClosed_le c continuous_const) fun i => h ⟨i, rfl⟩⟩).symm
theorem apply_iInf_of_directed [ConditionallyCompleteLattice T] [TopologicalSpace T] [OrderClosedTopology T] {f : L.Sub ι → T}
    (d : Directed (· ≥ ·) X) (m : Monotone f) (c : Continuous f) : f (⨅ i, X i) = ⨅ i, f (X i) :=
  (IsGLB.ciInf_eq ⟨Set.forall_mem_range.2 fun i => m (iInf_le X i), fun b h =>
    iInf_of_directed (p := (b ≤ f ·)) d (isClosed_le continuous_const c) fun i => h ⟨i, rfl⟩⟩).symm

theorem _root_.GaussianFoundations.Spec.map_iSup (φ : Spec L L') (d : Directed (· ≤ ·) X) : φ (⨆ i, X i) = ⨆ i, φ (X i) :=
  apply_iSup_of_directed (f := fun A => φ A) d (fun _ _ => φ.mono) φ.continuous
theorem _root_.GaussianFoundations.Spec.map_iInf (φ : Spec L L') (d : Directed (· ≥ ·) X) : φ (⨅ i, X i) = ⨅ i, φ (X i) :=
  apply_iInf_of_directed (f := fun A => φ A) d (fun _ _ => φ.mono) φ.continuous

end Directed

@[simp] theorem _root_.GaussianFoundations.Emb.map_iSup (φ : Emb L L') (X : I → L.Sub ι) : φ (⨆ i, X i) = ⨆ i, φ (X i) :=
  apply_iSup_of_class ⊤ φ.continuous.continuousWithinAt (by simp) (by simp) fun _ => trivial
@[simp] theorem _root_.GaussianFoundations.Emb.map_iInf (φ : Emb L L') (X : I → L.Sub ι) : φ (⨅ i, X i) = ⨅ i, φ (X i) :=
  apply_iInf_of_class ⊤ φ.continuous.continuousWithinAt (by simp) (by simp) fun _ => trivial

theorem _root_.GaussianFoundations.PartialRankEmbedding.map_iSup {P : Class L} (φ : PartialRankEmbedding P L') (c : P.Closed) (h : ∀ i, P (X i)) : φ (⨆ i, X i) = ⨆ i, φ (X i) :=
  apply_iSup_of_class P (φ.continuousOn _ (c.iSup_mem h)) (by simp) (fun _ _ => φ.map_sup) h
theorem _root_.GaussianFoundations.PartialRankEmbedding.map_iInf {P : Class L} (φ : PartialRankEmbedding P L') (c : P.Closed) (h : ∀ i, P (X i)) : φ (⨅ i, X i) = ⨅ i, φ (X i) :=
  apply_iInf_of_class P (φ.continuousOn _ (c.iInf_mem h)) (by simp) (fun _ _ => φ.map_inf) h

section
variable {X Y : J → L.Sub ι} {e : J → ℝ}

theorem excess_iSup_iSup_le (h : ∀ j, exc (X j) (Y j) ≤ e j) (s : HasSum e c) : exc (⨆ j, X j) (⨆ j, Y j) ≤ c :=
  le_of_tendsto_of_tendsto' (((continuous_excess₃ continuous_fst continuous_snd).tendsto (⨆ j, X j, ⨆ j, Y j)).comp
    ((tendsto_finsetSup X).prodMk_nhds (tendsto_finsetSup Y))) s fun t => (exc_finsetSup_le_sum t X Y).trans (Finset.sum_le_sum fun j _ => h j)
theorem excess_iInf_iInf_le (h : ∀ j, exc (X j) (Y j) ≤ e j) (s : HasSum e c) : exc (⨅ j, X j) (⨅ j, Y j) ≤ c :=
  le_of_tendsto_of_tendsto' (((continuous_excess₃ continuous_fst continuous_snd).tendsto (⨅ j, X j, ⨅ j, Y j)).comp
    ((tendsto_finsetInf X).prodMk_nhds (tendsto_finsetInf Y))) s fun t => (exc_finsetInf_le_sum₂ t X Y).trans (Finset.sum_le_sum fun j _ => h j)
theorem excess_iSup_le_sum (h : ∀ j, exc (X j) A ≤ e j) (s : HasSum e c) : exc (⨆ j, X j) A ≤ c :=
  (excess_mono₃ le_rfl iSup_const_le).trans (excess_iSup_iSup_le h s)
theorem excess_iInf_le_sum (h : ∀ j, exc A (X j) ≤ e j) (s : HasSum e c) : exc A (⨅ j, X j) ≤ c :=
  (excess_mono₃ le_iInf_const le_rfl).trans (excess_iInf_iInf_le h s)
end
end Ranked

section Sited
variable [Sited L] [Complete L] {X : I → L.Sub ι} {S : Set Site}

theorem on_iSup (h : ∀ i, On S (X i)) : On S (⨆ i, X i) := (On.closed S).iSup_mem h
theorem on_iInf (h : ∀ i, On S (X i)) : On S (⨅ i, X i) := (On.closed S).iInf_mem h
theorem _root_.GaussianFoundations.Galois.SubField.iSup_mem (F : SubField L) (h : ∀ i, F (X i)) : F (⨆ i, X i) := F.closed.iSup_mem h
theorem _root_.GaussianFoundations.Galois.SubField.iInf_mem (F : SubField L) (h : ∀ i, F (X i)) : F (⨅ i, X i) := F.closed.iInf_mem h

end Sited

section Tensor
variable [Tensor L] [Complete L] {X : I → L.Sub ι} {R : I → L.Sub Unit} {Y : L.Sub κ} {Q : L.Sub Unit}

theorem sup_pow_iInf (h : ∀ i, Indep Y (R i)) : Y ⊔ (⨅ i, R i).pow κ = ⨅ i, Y ⊔ (R i).pow κ := by
  refine apply_iInf_of_class (f := fun Q => Y ⊔ Q.pow κ) (Apart Y) (Continuous.continuousWithinAt (by fun_prop)) (by simp)
    (fun A B a b => eq_of_le_of_rk_le (by rw [pow_inf]; exact sup_inf_le) ?_) fun i => (h i).symm
  have r {Q} (q : Apart Y Q) := rk_sup_pow (Indep.symm q)
  have e := rk_sup_add_inf (Y ⊔ A.pow κ) (Y ⊔ B.pow κ)
  rw [← sup_sup_distrib_left, ← pow_sup, r a, r b, r ((Apart Y).sup a b)] at e
  rw [r ((Apart Y).inf a b)]; linear_combination e - (Nat.card κ - rk Y) * rk_sup_add_inf A B

end Tensor
end Maass
