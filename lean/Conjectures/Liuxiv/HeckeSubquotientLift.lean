import Mathlib

noncomputable section

namespace Liuxiv.HeckeSubquotientLift

/-- A simple group representation, without finiteness or dimension assumptions. -/
def IsSimpleRep {K G V : Type*} [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule K V, (∀ g : G, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤

theorem sep_of_simple_idempotent {K G V : Type*} [CommRing K] [Group G]
    [AddCommGroup V] [Module K V] {ρV : G →* Module.End K V} {eV : Module.End K V}
    (hV : IsSimpleRep ρV) (heV : LinearMap.range eV ≠ ⊥) :
    ∀ v : V, (∀ g : G, eV (ρV g v) = 0) → v = 0 := by
  intro v hv
  let W : Submodule K V :=
    { carrier := {x | ∀ g : G, eV (ρV g x) = 0}
      zero_mem' := by intro g; simp
      add_mem' := by intro x y hx hy g; simp [map_add, hx g, hy g]
      smul_mem' := by intro c x hx g; simp [map_smul, hx g] }
  have hWinv : ∀ g : G, ∀ x ∈ W, ρV g x ∈ W := by
    intro g x hx h
    have := hx (h * g)
    simpa [map_mul] using this
  have hvW : v ∈ W := hv
  rcases hV.2 W hWinv with hbot | htop
  · rw [hbot] at hvW
    simpa using hvW
  · exfalso
    apply heV
    rw [eq_bot_iff]
    rintro y ⟨x, rfl⟩
    have hxW : x ∈ W := by rw [htop]; trivial
    have hx0 : eV x = 0 := by simpa using hxW 1
    simpa using hx0

theorem hecke_simple_of_simple {K G V : Type*} [CommRing K] [Group G]
    [AddCommGroup V] [Module K V] {ρV : G →* Module.End K V} {eV : Module.End K V}
    (hV : IsSimpleRep ρV) {S : Submodule K V} (hS : S ≤ LinearMap.range eV)
    (hSinv : ∀ g : G, ∀ x ∈ S, eV (ρV g x) ∈ S) :
    S = ⊥ ∨ S = LinearMap.range eV := by
  by_cases hSbot : S = ⊥
  · exact Or.inl hSbot
  · right
    obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSbot
    let N : Submodule K V := Submodule.span K (Set.range (fun g : G => ρV g s))
    have hNinv : ∀ g : G, ∀ x ∈ N, ρV g x ∈ N := by
      intro g x hx
      refine Submodule.span_induction (p := fun x _ => ρV g x ∈ N) ?_ ?_ ?_ ?_ hx
      · intro y hy
        rcases hy with ⟨h, rfl⟩
        refine Submodule.subset_span ⟨g * h, ?_⟩
        simp [map_mul]
      · simp
      · intro a b _ _ ha hb
        rw [map_add]
        exact Submodule.add_mem N ha hb
      · intro c a _ ha
        rw [map_smul]
        exact Submodule.smul_mem N c ha
    have hNtop : N = ⊤ := by
      rcases hV.2 N hNinv with hbot | htop
      · exfalso
        apply hs0
        have hsN : s ∈ N := Submodule.subset_span ⟨1, by simp⟩
        rw [hbot] at hsN
        simpa using hsN
      · exact htop
    refine le_antisymm hS ?_
    rintro y ⟨x, rfl⟩
    have hxN : x ∈ N := by rw [hNtop]; trivial
    refine Submodule.span_induction (p := fun x _ => eV x ∈ S) ?_ ?_ ?_ ?_ hxN
    · intro z hz
      rcases hz with ⟨g, rfl⟩
      exact hSinv g s hsS
    · simp
    · intro a b _ _ ha hb
      simpa [map_add] using Submodule.add_mem S ha hb
    · intro c a _ ha
      simpa [map_smul] using Submodule.smul_mem S c ha

theorem simple_subquotient_of_filtration {R M S : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S]
    [IsSimpleOrder (Submodule R S)] {n : ℕ}
    (F : Fin (n + 1) → Submodule R M) (hF0 : F 0 = ⊥)
    (hFtop : F (Fin.last n) = ⊤) (P : Submodule R M) (q : P →ₗ[R] S)
    (hq : Function.Surjective q) :
    ∃ (k : Fin n) (P₁ : Submodule R M) (q₁ : P₁ →ₗ[R] S),
      P₁ ≤ F k.succ ∧ Function.Surjective q₁ ∧
      ∀ x : P₁, x.1 ∈ F k.castSucc → q₁ x = 0 := by
  classical
  let W : Fin (n + 1) → Submodule R M := fun i => P ⊓ F i
  let qW : ∀ i : Fin (n + 1), W i →ₗ[R] S :=
    fun i => q.comp (Submodule.inclusion inf_le_left)
  let goodIndex : Fin (n + 1) → Prop := fun i => LinearMap.range (qW i) ≠ ⊥
  have hWlast : W (Fin.last n) = P := by
    dsimp [W]
    rw [hFtop]
    simp
  have hlast : goodIndex (Fin.last n) := by
    dsimp [goodIndex]
    have hrange : LinearMap.range (qW (Fin.last n)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro s
      obtain ⟨p, rfl⟩ := hq s
      have hp : (p : M) ∈ W (Fin.last n) := by
        rw [hWlast]
        exact p.2
      exact ⟨⟨p.1, hp⟩, rfl⟩
    rw [hrange]
    exact bot_ne_top.symm
  have hzero : ¬ goodIndex 0 := by
    dsimp [goodIndex]
    have hW0 : W 0 = ⊥ := by
      dsimp [W]
      rw [hF0]
      simp
    have hrange : LinearMap.range (qW 0) = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨x, rfl⟩
      have hx : x = 0 := by
        apply Subtype.ext
        have hxmem : (x : M) ∈ (⊥ : Submodule R M) := by
          rw [← hW0]
          exact x.2
        simpa using hxmem
      simp [hx]
    rw [hrange]
    simp
  let good : Finset (Fin (n + 1)) := Finset.univ.filter goodIndex
  have hne : good.Nonempty := by
    refine ⟨Fin.last n, ?_⟩
    simp [good, hlast]
  let i0 : Fin (n + 1) := good.min' hne
  have hi0mem : i0 ∈ good := Finset.min'_mem good hne
  have hi0good : goodIndex i0 := by
    simpa [good] using (Finset.mem_filter.mp hi0mem).2
  have hprev : ∀ j : Fin (n + 1), j < i0 → ¬ goodIndex j := by
    intro j hj hh
    have hjg : j ∈ good := by
      simp [good, hh]
    have hle : i0 ≤ j := good.min'_le j hjg
    exact (not_le_of_gt hj) hle
  have hi0pos : 0 < i0.val := by
    by_contra hpos
    have hzeroVal : i0.val = 0 := Nat.eq_zero_of_not_pos hpos
    have hi0eq0 : i0 = 0 := Fin.ext hzeroVal
    apply hzero
    rwa [← hi0eq0]
  let k : Fin n := ⟨i0.val - 1, by
    have := i0.isLt
    omega⟩
  have hksucc : k.succ = i0 := by
    apply Fin.ext
    change k.val + 1 = i0.val
    have hkval : k.val = i0.val - 1 := rfl
    rw [hkval]
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt hi0pos)
  have hkcast : k.castSucc < i0 := by
    apply Fin.lt_def.mp
    change k.val < i0.val
    have hkval : k.val = i0.val - 1 := rfl
    rw [hkval]
    exact Nat.sub_lt hi0pos Nat.zero_lt_one
  have hprevI : ¬ goodIndex (k.castSucc : Fin (n + 1)) := hprev k.castSucc hkcast
  refine ⟨k, W i0, qW i0, ?_, ?_, ?_⟩
  · rw [← hksucc]
    exact inf_le_right
  · have hrange : LinearMap.range (qW i0) = ⊤ := by
      rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range (qW i0)) with hbot | htop
      · exact (hi0good hbot).elim
      · exact htop
    exact LinearMap.range_eq_top.mp hrange
  · intro x hx
    have hxW : x.1 ∈ W (k.castSucc : Fin (n + 1)) := by
      refine ⟨x.2.1, hx⟩
    let y : W (k.castSucc : Fin (n + 1)) := ⟨x.1, hxW⟩
    have hrange : LinearMap.range (qW (k.castSucc : Fin (n + 1))) = ⊥ := by
      by_contra hh
      exact hprevI hh
    have hy : qW (k.castSucc : Fin (n + 1)) y = 0 := by
      have hy_range : qW (k.castSucc : Fin (n + 1)) y ∈
          LinearMap.range (qW (k.castSucc : Fin (n + 1))) :=
        LinearMap.mem_range_self _ y
      simpa [hrange] using hy_range
    have hxy : qW i0 x = qW (k.castSucc : Fin (n + 1)) y := by
      dsimp [qW]
      rfl
    rw [hxy]
    exact hy

/-- The `G`-submodule generated by `U`. -/
def heckeSpan {K G B : Type*} [CommRing K] [Group G] [AddCommGroup B] [Module K B]
    (ρB : G →* Module.End K B) (U : Submodule K B) : Submodule K B :=
  ⨆ g : G, U.map (ρB g)

lemma le_heckeSpan {K G B : Type*} [CommRing K] [Group G] [AddCommGroup B] [Module K B]
    (ρB : G →* Module.End K B) (U : Submodule K B) : U ≤ heckeSpan ρB U := by
  intro u hu
  refine Submodule.mem_iSup_of_mem (1 : G) ?_
  refine Submodule.mem_map.mpr ⟨u, hu, ?_⟩
  simp

lemma heckeSpan_eq_span {K G B : Type*} [CommRing K] [Group G] [AddCommGroup B] [Module K B]
    (ρB : G →* Module.End K B) (U : Submodule K B) :
    heckeSpan ρB U = Submodule.span K (Set.range (fun p : G × U => ρB p.1 p.2.1)) := by
  apply le_antisymm
  · refine iSup_le ?_
    intro g
    rintro y ⟨u, hu, rfl⟩
    exact Submodule.subset_span ⟨(g, ⟨u, hu⟩), rfl⟩
  · rw [Submodule.span_le]
    rintro y ⟨⟨g, u⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem g (Submodule.mem_map.mpr ⟨u.1, u.2, rfl⟩)

theorem lift_hecke_surjection {K G B V : Type*} [CommRing K] [Group G]
    [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V]
    {ρB : G →* Module.End K B} {ρV : G →* Module.End K V}
    {eB : Module.End K B} {eV : Module.End K V}
    (hV : IsSimpleRep ρV) (heV : LinearMap.range eV ≠ ⊥)
    {U : Submodule K B}
    (hU_hecke : ∀ (g : G) (u : B), u ∈ U → eB (ρB g u) ∈ U)
    {q : U →ₗ[K] V}
    (hq_range : LinearMap.range q = LinearMap.range eV)
    (hq_hecke : ∀ (g : G) (u : U),
      q ⟨eB (ρB g u.1), hU_hecke g u.1 u.2⟩ = eV (ρV g (q u))) :
    ∃! Q : heckeSpan ρB U →ₗ[K] V,
      (∀ u : U, Q (Submodule.inclusion (le_heckeSpan ρB U) u) = q u) ∧
      (∀ (g : G) (m : heckeSpan ρB U),
        ∃ hm : ρB g m.1 ∈ heckeSpan ρB U,
          Q ⟨ρB g m.1, hm⟩ = ρV g (Q m)) ∧
      Function.Surjective Q := by
  classical
  let F := (G × U) →₀ K
  let vB : G × U → B := fun p => ρB p.1 p.2.1
  let vV : G × U → V := fun p => ρV p.1 (q p.2)
  let π : F →ₗ[K] B := Finsupp.linearCombination K vB
  let φ : F →ₗ[K] V := Finsupp.linearCombination K vV
  have hπrange : LinearMap.range π = heckeSpan ρB U := by
    dsimp [π, vB]
    rw [Finsupp.range_linearCombination]
    exact (heckeSpan_eq_span ρB U).symm
  have hker : LinearMap.ker π ≤ LinearMap.ker φ := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    refine sep_of_simple_idempotent hV heV (φ f) ?_
    intro h
    let T : Module.End K V := eV.comp (ρV h)
    let L : Module.End K B := eB.comp (ρB h)
    let vU : G × U → U := fun p =>
      ⟨eB (ρB (h * p.1) p.2.1), hU_hecke (h * p.1) p.2.1 p.2.2⟩
    let ψU : F →ₗ[K] U := Finsupp.linearCombination K vU
    have hco_fun : (fun p : G × U => ((vU p : U) : B)) = (fun p => L (vB p)) := by
      funext p
      dsimp [vU, L, vB]
      rw [map_mul]
      rfl
    have hco : U.subtype.comp ψU = L.comp π := by
      calc
        U.subtype.comp ψU = Finsupp.linearCombination K (fun p : G × U => ((vU p : U) : B)) := by
          dsimp [F, ψU]
          exact (Finsupp.linearCombination_linear_comp K (v := vU) U.subtype).symm
        _ = Finsupp.linearCombination K (fun p => L (vB p)) := by rw [hco_fun]
        _ = L.comp π := by
          dsimp [F, π, L, vB]
          exact Finsupp.linearCombination_linear_comp K (v := vB) L
    have hcomp_fun : (fun p : G × U => q (vU p)) = (fun p => T (vV p)) := by
      funext p
      dsimp [vU, T, vV]
      rw [hq_hecke (h * p.1) p.2]
      rw [map_mul]
      rfl
    have hcompq : q.comp ψU = T.comp φ := by
      calc
        q.comp ψU = Finsupp.linearCombination K (fun p : G × U => q (vU p)) := by
          dsimp [F, ψU]
          exact (Finsupp.linearCombination_linear_comp K (v := vU) q).symm
        _ = Finsupp.linearCombination K (fun p => T (vV p)) := by rw [hcomp_fun]
        _ = T.comp φ := by
          dsimp [F, φ, T, vV]
          exact Finsupp.linearCombination_linear_comp K (v := vV) T
    have hψ0 : ψU f = 0 := by
      apply Subtype.ext
      have hc : ((ψU f : U) : B) = (L.comp π) f := by
        rw [← hco]
        rfl
      rw [hc]
      simp [hf]
    change T (φ f) = 0
    have hEq : T (φ f) = q (ψU f) := by
      simpa using (LinearMap.congr_fun hcompq f).symm
    rw [hEq, hψ0]
    simp
  let Qbar : F ⧸ LinearMap.ker π →ₗ[K] V :=
    (LinearMap.ker π).liftQ φ hker
  let eQ : (F ⧸ LinearMap.ker π) ≃ₗ[K] LinearMap.range π :=
    LinearMap.quotKerEquivRange π
  let Qrange : LinearMap.range π →ₗ[K] V := Qbar.comp eQ.symm.toLinearMap
  let eM : LinearMap.range π ≃ₗ[K] heckeSpan ρB U :=
    LinearEquiv.ofEq _ _ hπrange
  let Q : heckeSpan ρB U →ₗ[K] V := Qrange.comp eM.symm.toLinearMap
  have hQπ : ∀ f : F, Q (eM ⟨π f, LinearMap.mem_range_self π f⟩) = φ f := by
    intro f
    change Qrange (eM.symm (eM ⟨π f, LinearMap.mem_range_self π f⟩)) = φ f
    rw [eM.symm_apply_apply]
    change Qbar (eQ.symm ⟨π f, LinearMap.mem_range_self π f⟩) = φ f
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have mem_gen : ∀ (g : G) (u : U), ρB g u.1 ∈ heckeSpan ρB U :=
    fun g u => Submodule.mem_iSup_of_mem g (Submodule.mem_map.mpr ⟨u.1, u.2, rfl⟩)
  have hgen : ∀ (g : G) (u : U),
      Q ⟨ρB g u.1, mem_gen g u⟩ = ρV g (q u) := by
    intro g u
    let f : F := Finsupp.single (g, u) 1
    have hπf : π f = ρB g u.1 := by
      dsimp [π, f]
      rw [Finsupp.linearCombination_single]
      simp [vB]
    have hφf : φ f = ρV g (q u) := by
      dsimp [φ, f]
      rw [Finsupp.linearCombination_single]
      simp [vV]
    have hy : eM ⟨π f, LinearMap.mem_range_self π f⟩ =
        (⟨ρB g u.1, mem_gen g u⟩ : heckeSpan ρB U) := by
      apply Subtype.ext
      simp [eM, hπf]
    rw [← hy, hQπ, hφf]
  have hQext : ∀ u : U, Q (Submodule.inclusion (le_heckeSpan ρB U) u) = q u := by
    intro u
    have h1 : (⟨ρB (1 : G) u.1, mem_gen (1 : G) u⟩ : heckeSpan ρB U) =
        Submodule.inclusion (le_heckeSpan ρB U) u := by
      apply Subtype.ext
      simp
    rw [← h1]
    simpa using hgen (1 : G) u
  have hspan_inv : ∀ (g : G) {x : B}, x ∈ heckeSpan ρB U → ρB g x ∈ heckeSpan ρB U := by
    intro g x hx
    rw [heckeSpan_eq_span] at hx ⊢
    refine Submodule.span_induction
      (p := fun x _ => ρB g x ∈ Submodule.span K (Set.range (fun p : G × U => ρB p.1 p.2.1)))
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨⟨k, u⟩, rfl⟩
      refine Submodule.subset_span ⟨(g * k, u), ?_⟩
      simp [map_mul]
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  have hQequiv : ∀ (g : G) (m : heckeSpan ρB U),
      ∃ hm : ρB g m.1 ∈ heckeSpan ρB U,
        Q ⟨ρB g m.1, hm⟩ = ρV g (Q m) := by
    intro g m
    refine ⟨hspan_inv g m.2, ?_⟩
    let s := Set.range (fun p : G × U => ρB p.1 p.2.1)
    have hmspan : m.1 ∈ Submodule.span K s := by
      have h' : m.1 ∈ Submodule.span K (Set.range (fun p : G × U => ρB p.1 p.2.1)) :=
        (heckeSpan_eq_span ρB U) ▸ m.2
      simpa [s] using h'
    have hP : ∀ x (hx : x ∈ Submodule.span K s),
        Q ⟨ρB g x, hspan_inv g (by rw [heckeSpan_eq_span]; exact hx)⟩ =
          ρV g (Q ⟨x, by rw [heckeSpan_eq_span]; exact hx⟩) := by
      intro x hx
      refine Submodule.span_induction
        (p := fun x hx => Q ⟨ρB g x, hspan_inv g (by rw [heckeSpan_eq_span]; exact hx)⟩ =
          ρV g (Q ⟨x, by rw [heckeSpan_eq_span]; exact hx⟩)) ?_ ?_ ?_ ?_ hx
      · intro y hy
        rcases hy with ⟨⟨k, u⟩, rfl⟩
        have hleft : Q ⟨ρB g (ρB k u.1),
            hspan_inv g (by
              rw [heckeSpan_eq_span]
              exact Submodule.subset_span ⟨(k, u), rfl⟩)⟩ =
            ρV (g * k) (q u) := by
          have heq : (⟨ρB g (ρB k u.1),
              hspan_inv g (by
                rw [heckeSpan_eq_span]
                exact Submodule.subset_span ⟨(k, u), rfl⟩)⟩ : heckeSpan ρB U) =
              ⟨ρB (g * k) u.1, mem_gen (g * k) u⟩ := by
            apply Subtype.ext
            simp [map_mul]
          rw [heq, hgen]
        have hright : Q ⟨ρB k u.1, by
              rw [heckeSpan_eq_span]
              exact Submodule.subset_span ⟨(k, u), rfl⟩⟩ = ρV k (q u) := by
          have heq : (⟨ρB k u.1, by
              rw [heckeSpan_eq_span]
              exact Submodule.subset_span ⟨(k, u), rfl⟩⟩ : heckeSpan ρB U) =
              ⟨ρB k u.1, mem_gen k u⟩ := by
            apply Subtype.ext
            rfl
          rw [heq, hgen]
        rw [hleft, hright]
        simp [map_mul]
      · have hz1 : (⟨ρB g 0, hspan_inv g (by
              rw [heckeSpan_eq_span]
              exact Submodule.zero_mem _)⟩ : heckeSpan ρB U) = 0 := by
          apply Subtype.ext
          simp
        have hz2 : (⟨0, by
              rw [heckeSpan_eq_span]
              exact Submodule.zero_mem _⟩ : heckeSpan ρB U) = 0 := by
          apply Subtype.ext
          simp
        rw [hz1, hz2]
        simp
      · intro a b ha_mem hb_mem ha hb
        have ha_hecke : a ∈ heckeSpan ρB U := by
          rw [heckeSpan_eq_span]
          exact ha_mem
        have hb_hecke : b ∈ heckeSpan ρB U := by
          rw [heckeSpan_eq_span]
          exact hb_mem
        have h1 : (⟨ρB g (a + b), hspan_inv g (by
              rw [heckeSpan_eq_span]
              exact Submodule.add_mem _ ha_mem hb_mem)⟩ : heckeSpan ρB U) =
            (⟨ρB g a, hspan_inv g ha_hecke⟩ : heckeSpan ρB U) +
              ⟨ρB g b, hspan_inv g hb_hecke⟩ := by
          apply Subtype.ext
          simp [map_add]
        have h2 : (⟨a + b, by
              rw [heckeSpan_eq_span]
              exact Submodule.add_mem _ ha_mem hb_mem⟩ : heckeSpan ρB U) =
            (⟨a, by rw [heckeSpan_eq_span]; exact ha_mem⟩ : heckeSpan ρB U) +
              ⟨b, by rw [heckeSpan_eq_span]; exact hb_mem⟩ := by
          apply Subtype.ext
          simp
        rw [h1, h2]
        rw [map_add, map_add, map_add, ha, hb]
      · intro c a ha_mem ha
        have ha_hecke : a ∈ heckeSpan ρB U := by
          rw [heckeSpan_eq_span]
          exact ha_mem
        have h1 : (⟨ρB g (c • a), hspan_inv g (by
              rw [heckeSpan_eq_span]
              exact Submodule.smul_mem _ c ha_mem)⟩ : heckeSpan ρB U) =
            c • (⟨ρB g a, hspan_inv g ha_hecke⟩ : heckeSpan ρB U) := by
          apply Subtype.ext
          simp
        have h2 : (⟨c • a, Submodule.smul_mem _ c ha_hecke⟩ : heckeSpan ρB U) =
            c • (⟨a, by rw [heckeSpan_eq_span]; exact ha_mem⟩ : heckeSpan ρB U) := by
          apply Subtype.ext
          simp
        rw [h1, h2]
        rw [map_smul, map_smul, map_smul, ha]
    exact hP m.1 hmspan
  have hrange_q_le : LinearMap.range q ≤ LinearMap.range Q := by
    rintro y ⟨u, rfl⟩
    exact ⟨Submodule.inclusion (le_heckeSpan ρB U) u, hQext u⟩
  have hQrange_ne_bot : LinearMap.range Q ≠ ⊥ := by
    have hq_ne_bot : LinearMap.range q ≠ ⊥ := by
      rw [hq_range]
      exact heV
    intro hbot
    apply hq_ne_bot
    rw [eq_bot_iff]
    intro y hy
    have hyQ : y ∈ LinearMap.range Q := hrange_q_le hy
    rw [hbot] at hyQ
    simpa using hyQ
  have hQrange_inv : ∀ g : G, ∀ y ∈ LinearMap.range Q, ρV g y ∈ LinearMap.range Q := by
    intro g y hy
    rcases hy with ⟨m, rfl⟩
    rcases hQequiv g m with ⟨hm, heq⟩
    exact ⟨⟨ρB g m.1, hm⟩, heq⟩
  have hQsurj : Function.Surjective Q := by
    have htop : LinearMap.range Q = ⊤ := by
      rcases hV.2 (LinearMap.range Q) hQrange_inv with hbot | htop
      · exact (hQrange_ne_bot hbot).elim
      · exact htop
    exact LinearMap.range_eq_top.mp htop
  refine ⟨Q, ⟨hQext, hQequiv, hQsurj⟩, ?_⟩
  intro Q' hQ'
  rcases hQ' with ⟨hQ'ext, hQ'equiv, _hQ'surj⟩
  have hQ'π : ∀ f : F,
      Q' (eM ⟨π f, LinearMap.mem_range_self π f⟩) = φ f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero =>
        have h0 : eM ⟨π 0, LinearMap.mem_range_self π 0⟩ = 0 := by
          apply Subtype.ext
          simp [eM, π]
        rw [h0]
        simp [φ]
    | add f g hf hg =>
        have hadd : eM ⟨π (f + g), LinearMap.mem_range_self π (f + g)⟩ =
            eM ⟨π f, LinearMap.mem_range_self π f⟩ +
              eM ⟨π g, LinearMap.mem_range_self π g⟩ := by
          apply Subtype.ext
          simp [eM, map_add]
        rw [hadd]
        simp [map_add, hf, hg]
    | single p a =>
        rcases p with ⟨g, u⟩
        have hsingle : eM ⟨π (Finsupp.single (g, u) a),
              LinearMap.mem_range_self π (Finsupp.single (g, u) a)⟩ =
            a • (⟨ρB g u.1, mem_gen g u⟩ : heckeSpan ρB U) := by
          apply Subtype.ext
          change π (Finsupp.single (g, u) a) = a • ρB g u.1
          dsimp [π]
          rw [Finsupp.linearCombination_single]
        have hgen' : Q' ⟨ρB g u.1, mem_gen g u⟩ = ρV g (q u) := by
          rcases hQ'equiv g (Submodule.inclusion (le_heckeSpan ρB U) u) with ⟨hm, hval⟩
          simpa [hQ'ext u] using hval
        rw [hsingle, map_smul, hgen']
        change a • ρV g (q u) = φ (Finsupp.single (g, u) a)
        dsimp [φ]
        rw [Finsupp.linearCombination_single]
  apply LinearMap.ext
  intro m
  have hm : m.1 ∈ LinearMap.range π := by
    rw [hπrange]
    exact m.2
  rcases hm with ⟨f, hf⟩
  have hm_eq : m = eM ⟨π f, LinearMap.mem_range_self π f⟩ := by
    apply Subtype.ext
    simp [eM, hf]
  rw [hm_eq]
  exact hQ'π f |>.trans (hQπ f).symm

end Liuxiv.HeckeSubquotientLift
