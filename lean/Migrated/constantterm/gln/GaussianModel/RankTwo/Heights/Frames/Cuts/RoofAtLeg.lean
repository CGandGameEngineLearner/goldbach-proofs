import GaussianModel.RankTwo.Heights.Frames.Cuts.Roof

noncomputable section
namespace RankTwoForms.Heights.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set ValuedField Points

section
variable {K : Lin} [Tensor K] {P : Type} {X N M N' M' : Space K P} {C : K.Sub Unit} {T : Set Site}

structure Same (N M : Space K P) : Prop where
  left : N.Valid
  right : M.Valid
  source : N.source = M.source
  rank : N.rank = M.rank
  kernel (z) : N.source ⊓ N.kernel z = M.source ⊓ M.kernel z

theorem Same.refl (n : N.Valid) : Same N N := ⟨n, n, rfl, rfl, fun _ => rfl⟩

theorem Same.mul (h : Same N M) (k : Same N' M') (d : Disjoint N.sites N'.sites) (e : Disjoint M.sites M'.sites) : Same (N * N') (M * M') := by
  have {N N' : Space K P} (n : N.Valid) (m : N'.Valid) (d : Disjoint N.sites N'.sites) (z) :=
    RankTwoForms.inf_inf_sup n.source_on (n.kernel_on z) (On.compl m.source_on d) (On.compl (m.kernel_on z) d)
  exact ⟨h.left.mul k.left d, h.right.mul k.right e, by simp [h.source, k.source], by simp [h.rank, k.rank], fun z =>
    (this h.left k.left d z).symm.trans (.trans (by rw [h.kernel, k.kernel, h.source, k.source]) (this h.right k.right e z))⟩

theorem Same.sample_eq (h : Same N M) (l : C ≤ N.source) : sampledSystem₂ C N.kernel = sampledSystem₂ C M.kernel := by
  have := h.left.hasLim; have := h.right.hasLim
  exact sample_eq_iff.2 ⟨1, perm_one _, fun z => by rw [perm_one, ← inf_of_le_left l, inf_assoc, h.kernel, inf_assoc, h.source]⟩

theorem Same.share_eq [ValuedField K] (h : Same N M) (l : C ≤ N.source) (v m) : N.share v m (lat C) = M.share v m (lat C) := by
  have e (N : Space K P) (l : C ≤ N.source) := v.lenShare_vanish_inf (M := N.lat) ((lat_mono l).trans inf_le_left) inf_le_left N.kernel m
  rw [Space.share, Space.share, ← e N l, ← e M (h.source ▸ l), funext h.kernel, Space.lat, h.source, h.rank]

theorem exists_factors {A B : Samp K P} {r} (x : X.Valid) (e : X.toSample₂ = A * B) (b : ∀ z, B.rank z = r) (p : 0 < r) (c : T.Countable) :
    ∃ N M : Space K P, N.Valid ∧ M.Valid ∧ Disjoint N.sites M.sites ∧ (N.sites ∪ M.sites) ∩ T ⊆ X.sites ∧ N.toSample₂ = A ∧ M.toSample₂ = B ∧ Same X (N * M) := by
  obtain ⟨N, n, -, rn, rfl⟩ := Space.exists_off (X := A) (r := X.rank / r) (fun z => by simp [← congrFun x.rank_toSample z, e, b, p.ne']) (div_pos x.rank_pos p) countable_empty
  obtain ⟨M, m, d, rfl, rfl⟩ := Space.exists_off b p n.countable
  have v := n.mul m d
  have := v.hasLim; have := x.hasLim
  obtain ⟨g, s, k⟩ := sample_eq_iff.1 ((Space.toSample_mul n m d).trans e.symm)
  obtain ⟨π, off, eq⟩ := exists_move (U := (cond · (N * M).sites ∅)) (V := (cond · X.sites ∅)) (fun _ => g) (Bool.forall_bool.2 ⟨by simp, v.countable⟩) (by simp) (by simp) v.countable c
  let f (N : Space K P) : Space K P := ⟨π '' N.sites, perm π N.source, fun z => perm π (N.kernel z), N.rank⟩
  have h {N : Space K P} (n : N.Valid) : (f N).Valid ∧ (f N).toSample₂ = N.toSample₂ :=
    have m : (f N).Valid := ⟨n.countable.image _, On.image n.source_on _, fun z => On.image (n.kernel_on z) _, by simpa [f] using n.rank_eq, n.rank_pos⟩
    have := m.hasLim; have := n.hasLim
    ⟨m, (sample_eq_iff.2 ⟨π, rfl, fun _ => Hom.map_inf ..⟩).symm⟩
  have d' := (disjoint_image_iff π.injective).2 d
  refine ⟨f N, f M, (h n).1, (h m).1, d', ?_, (h n).2, (h m).2, x, (h n).1.mul (h m).1 d', (perm_eq (eq true) v.source_on x.source_on s).symm.trans (Hom.map_inf ..),
    by simp [f, rn, p.ne'], fun z => (perm_eq (eq true) (Class.inf _ v.source_on (v.kernel_on z)) (Class.inf _ x.source_on (x.kernel_on z)) (k z)).symm.trans (by simp [f])⟩
  rintro _ ⟨i, t⟩
  obtain ⟨s, l, rfl⟩ := (image_union ..).ge i
  obtain ⟨_ | _, -, h⟩ := off s l t
  exacts [h.elim, h]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {u : MainLog} {θ η : ℝ} {T : Set Site}

theorem exists_split {X : Space ℋ.K ℋ.Q.P} {D s} (x : X.Valid ∧ ∃ M, ℋ.IsLattice u D M ∧ X.toSample₂ = M * ℋ.plain u s) (c : T.Countable) :
    ∃ N G F, ℋ.Holds u D N ∧ G.Valid ∧ Disjoint N.sites G.sites ∧ G.source = ⊤ ∧ ℋ.Values u F G.kernel ∧ sys ⊤ F = prod S j s ∧ Same X (N * G) ∧
      (N.sites ∪ G.sites) ∩ T ⊆ X.sites := by
  obtain ⟨x, M, m, e⟩ := x
  have r (z) : (ℋ.plain u s).rank z = 2⁻¹ ^ s.card := by
    clear e
    induction s using Multiset.induction with
    | empty => simp [Sample.plain]
    | cons m s h =>
      have : HasLim ((ℋ.sample u).value · m) := .of_on S.countable fun _ => Sample.on_value ..
      simp only [Sample.plain, Multiset.map_cons, Multiset.prod_cons, Samp.rank_mul] at h ⊢
      rw [h, Sample.member, Samp.rank_sampledSystem]; norm_num [exc, ℋ.Q.rk_value, pow_succ']
  obtain ⟨N, G, n, g, d, i, rfl, f, same⟩ := exists_factors x e r (by positivity) c
  obtain ⟨F, -, -, -, -, k⟩ := exists_block S j s countable_empty
  obtain ⟨B, b, e⟩ := (Huge.reduces_iff (N := ⊤) (A := F) (Y := G.toSample₂)).1 (by simpa [k, f] using ℋ.reduces_plain u s)
  have := b.hasLim; have := g.hasLim
  obtain ⟨a, e, e'⟩ := sample_eq_iff.1 e
  simp [← e, top_inf_eq] at e'
  exact ⟨N, G, perm a F, ⟨n, m⟩, g, d, by simp [← e], by simpa only [e'] using b.perm a, by simpa [k] using sys_perm a ⊤ F, same, i⟩

theorem Generates.space {Y C A X₀} {X N M : Space ℋ.K ℋ.Q.P} (h : Generates ℋ u θ η Y C A) (p : 0 < θ) (s : Same X (N * M)) (n : N.Valid) (m : M.Valid)
    (d : Disjoint N.sites M.sites) (e : M.source = ℋ.emb u C) (v : ℋ.Values u A M.kernel) (o : On N.sitesᶜ (ℋ.emb u Y)) (x : X₀ = N.source) :
    X.rank ≤ rk (X₀ ⊓ ℋ.emb u Y) ∧ (1 - η) * θ ≤ X.share ℋ.Q.w (fun _ => θ) (lat (X₀ ⊓ ℋ.emb u Y)) := by
  have r : exc (Fun.const E C) A = M.rank := by rw [← v.share_emb Huge.w_mem, ← e, m.mean_share]
  have l := e ▸ (ℋ.emb u).mono h.le
  have k := h.share v
  have i : lat (ℋ.emb u Y) ≤ M.lat := lat_mono l
  have o' := n.source_on
  rw [r, Weight.shareAt, ← e, le_div_iff₀ p] at k
  rw [x, s.share_eq (s.source ▸ inf_le_inf_left _ l), ← lat_mul_lat, Space.share_mul_left n m d _ _ (by sites), Space.share, le_div_iff₀ m.rank_pos, s.rank]
  refine ⟨(mul_le_mul ((n.mean_share (v := ℋ.Q.w)).ge.trans ((ℋ.Q.w.mono fun _ => excess_le_rk₂ ..).trans_eq (by simp))) (r ▸ h.rank) m.rank_pos.le
    (rk_nonneg N.source)).trans (by simpa using (excess_inf_sup_of_on_compl₂ o' (Class.bot _) o (Class.bot _)).ge), by linarith⟩

variable [Complete E] [IsRich E] {𝓛 : Legs S j} {Z R : Sys (Fun E)}

theorem Roof.exists_place {X} (ρ : Roof 𝓛 θ η X Z R) {V : Bool → Set Site} {F : Bool → _} (d : Disjoint (V true) (V false)) (o : ∀ k, On (V k) (F k))
    (e : ∀ k, sys ⊤ (F k) = X k) (c : T.Countable) (h : ∀ k, Generates 𝓛.toHuge u θ η (ρ.Y k) ρ.N (ρ.F k ⊔ ρ.A)) :
    ∃ ρ : Roof 𝓛 θ η X Z R, (∀ k, Generates 𝓛.toHuge u θ η (ρ.Y k) ρ.N (ρ.F k ⊔ ρ.A)) ∧ ρ.F = F ∧ Disjoint T (ρ.W ∪ ρ.Q) ∧ ∀ k, ρ.U k ∩ T ⊆ V k := by
  choose g _ e using fun k => sys_eq_iff.1 ((ρ.side k).trans (e k).symm)
  have sub (k) : ρ.U k ⊆ ρ.U true ∪ ρ.U false := by cases k <;> simp
  obtain ⟨π, off, eq⟩ := exists_move g (fun k => ρ.countable.mono (show ρ.U k ⊆ ρ.U true ∪ ρ.U false ∪ ρ.W ∪ ρ.Q from fun _ m => Or.inl (Or.inl (sub k m)))) ρ.apart.1 d ρ.countable c
  refine ⟨ρ.move π, fun k => by simpa only [Hom.map_sup, Roof.move] using (h k).perm π,
    funext fun k => perm_eq (eq k) (ρ.on_side k).1 (o k) (e k), disjoint_right.2 fun _ l t => ?_, fun k => ?_⟩
  · obtain ⟨s, m, rfl⟩ := (image_union ..).ge l
    obtain ⟨k, i, -⟩ := off s (m.imp_left .inr) t
    exact ρ.apart.2.1.notMem_of_mem_left (sub k i) m
  · rintro _ ⟨⟨s, m, rfl⟩, t⟩
    obtain ⟨l, i, h⟩ := off s (.inl (.inl (sub k m))) t
    have := ρ.apart.1.notMem_of_mem_left (a := s)
    cases k <;> cases l <;> tauto

theorem exists_space {N A U} (x : (sys (Fun.const E N) A).Over (surface S j).const (surface S j).field) (n : On U N) (a : On U A) (cU : U.Countable) (c : T.Countable)
    (d : Disjoint T U) : ∃ B : Space ℋ.K ℋ.Q.P, B.Valid ∧ U ⊆ B.sites ∧ Disjoint T B.sites ∧ B.source = ℋ.emb u N ∧ B.rank = exc (Fun.const E N) A ∧
      ℋ.Values u (Fun.const E N ⊓ A) B.kernel := by
  obtain ⟨-, f, p⟩ := Sys.over_sys.1 x
  obtain ⟨V, -, v, i⟩ := (infinite_univ (α := Site)).exists_subset_countable_infinite
  obtain ⟨g, e⟩ := Site.exists_disjoint v (c.union cU)
  rw [disjoint_union_left] at e
  obtain ⟨B, b, h⟩ := ℋ.exists_values_between u (M := ⊥) (U := g '' V) ((surface S j).field.inf (const_mem_field S j N) f) (by simp) inf_le_left cU
    (e.2.sdiff_eq_right.symm ▸ i.image g.injective.injOn) (Class.inf _ ((Fun.const E).on n) a) (Class.bot _) n
  exact ⟨⟨_, _, B, exc (Fun.const E N) A⟩, ⟨cU.union (v.image g), On.inl ((ℋ.emb u).on n), (h · |>.1), fun z => by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; simp [inf_of_le_right (h z).2.2.1, (h z).2.2.2], p⟩,
    subset_union_left, d.union_right e.1, rfl, rfl, b⟩

theorem exists_relations {M W : Space ℋ.K ℋ.Q.P} {C Z' Λ} (m : ℋ.Holds u Z M) (w : ℋ.Holds u Z' W) (c : ℋ.IsLattice u R (sampledSystem₂ C W.kernel)) (l : C ≤ W.source)
    (o : On (W.sites ∪ T) C) (d : Disjoint M.sites (W.sites ∪ T)) (p : 0 < R.rank) (q : 0 ≤ Λ) : ∃ J, On ((M * W).sites ∪ T) J ∧
      ∀ v ∈ ℋ.means, exc (M.source ⊓ C) J + Λ * v.share (M * W).kernel J ≤ (Z * R).hull (surface S j).const Λ * (M * W).rank := by
  have h := m.mul w (d.mono_right subset_union_left)
  have := h.valid.hasLim; have := m.valid.hasLim; have := w.valid.hasLim
  have k := ℋ.Q.w.isMinimiser Λ (M.source ⊓ C) (M * W).kernel
  have c := sampled_mul_of_disjoint d m.valid.source_on m.valid.kernel_on o (On.inl <| w.valid.kernel_on ·) ▸ m.lattice.mul c
  have l : M.source ⊓ C ≤ (M * W).source := inf_le_inf_left _ l
  refine ⟨_, ℋ.Q.w.on_minimiser Λ (union_assoc .. ▸ Class.inf _ (On.inl m.valid.source_on) (On.inr o)) (On.inl <| h.valid.kernel_on ·), fun v i => ?_⟩
  rw [h.share_eq i (k.le.trans l), k.eq, ← Samp.hull_sampled (A := (M * W).kernel) (l := q)]
  refine (c.hull_le Huge.w_mem (by simpa using mul_pos (m.rank_eq ▸ m.valid.rank_pos) p)).trans (mul_le_mul_of_nonneg_left ?_ (Sys.hull_nonneg q))
  rw [← c.mean_rank Huge.w_mem, ← h.valid.mean_share (v := ℋ.Q.w)]
  exact ℋ.Q.w.mono fun z => by simp only [Samp.rank_sampledSystem, Space.mul_kernel]; gcongr

set_option maxHeartbeats 400000 in
theorem Roof.at_leg {s : Bool → _} {D : Bool → Sys (Fun E)} (ρ : Roof 𝓛 θ η (fun k => prod S j (s k)) Z R) (p : 0 < θ) (e : η ≤ 2⁻¹)
    (od : ∀ k, (D k).Over (surface S j).const (surface S j).field) : 𝓛.Likely η fun u =>
    ∀ X : Bool → Space 𝓛.K 𝓛.Q.P, (∀ k, (X k).Valid ∧ ∃ M, 𝓛.IsLattice u (D k) M ∧ (X k).toSample₂ = M * 𝓛.plain u (s k)) →
      Disjoint (X true).sites (X false).sites → ∀ T : Set Site, T.Countable → (∀ k, Disjoint T (X k).sites) →
      ∃ (B : Space 𝓛.K 𝓛.Q.P) (Q : Set Site) (Y : Bool → 𝓛.K.Sub Unit), (∃ Z, Z.Over (surface S j).const (surface S j).field ∧ 𝓛.Holds u Z B) ∧
        Q.Countable ∧ Disjoint B.sites Q ∧ Disjoint (T ∪ (X true * X false).sites) (B.sites ∪ Q) ∧
        (∀ k, Y k ≤ (X k * B).source ∧ On ((X k * B).sites ∪ Q) (Y k) ∧ (X k * B).rank ≤ rk (Y k) ∧
          (1 - η) * θ ≤ (X k * B).share 𝓛.Q.w (fun _ => θ) (lat (Y k))) ∧
        ∀ Z M, Z.Over (surface S j).const (surface S j).field → 𝓛.Holds u Z M → M.sites ⊆ T → ∀ Λ ≥ 0,
          ∃ J, On ((M * (X true * X false * B)).sites ∪ Q) J ∧ ∀ v ∈ 𝓛.means,
            exc (M.source ⊓ ((X true).source ⊓ Y false ⊔ (X false).source ⊓ Y true)) J + Λ * v.share (M * (X true * X false * B)).kernel J ≤
              (Z * (D true * D false * R)).hull (surface S j).const Λ * (M * (X true * X false * B)).rank := by
  refine ρ.good.mono fun u good X x d T cT dT => ?_
  obtain ⟨N, G, F, h, dl⟩ : ∃ (N G : Bool → Space 𝓛.K 𝓛.Q.P) (F : Bool → _), (∀ k, 𝓛.Holds u (D k) (N k) ∧ (G k).Valid ∧ Disjoint (N k).sites (G k).sites ∧ (G k).source = ⊤ ∧
      𝓛.Values u (F k) (G k).kernel ∧ sys ⊤ (F k) = prod S j (s k) ∧ Same (X k) (N k * G k) ∧ Disjoint T ((N k).sites ∪ (G k).sites)) ∧
      Disjoint ((X true).sites ∪ ((N true).sites ∪ (G true).sites)) ((X false).sites ∪ ((N false).sites ∪ (G false).sites)) := by
    obtain ⟨N, G, F, n, g, a, b, c, e, f, i⟩ := exists_split (x true) (cT.union (x false).1.countable)
    obtain ⟨N', G', F', n', g', a', b', c', e', f', i'⟩ := exists_split (x false) (cT.union ((x true).1.countable.union (n.valid.countable.union g.countable)))
    have left : Disjoint (N.sites ∪ G.sites) (X false).sites :=
      disjoint_left.2 fun _ m t => d.notMem_of_mem_right t (i ⟨m, .inr t⟩)
    have right : Disjoint ((X true).sites ∪ (N.sites ∪ G.sites)) (N'.sites ∪ G'.sites) :=
      disjoint_left.2 fun _ m t => (d.union_left left).notMem_of_mem_left m (i' ⟨t, .inr m⟩)
    have off : Disjoint T (N.sites ∪ G.sites) := disjoint_left.2 fun _ m t => (dT true).notMem_of_mem_left m (i ⟨t, .inl m⟩)
    have off' : Disjoint T (N'.sites ∪ G'.sites) := disjoint_left.2 fun _ m t => (dT false).notMem_of_mem_left m (i' ⟨t, .inl m⟩)
    exact ⟨(cond · N N'), (cond · G G'), (cond · F F'), Bool.forall_bool.2 ⟨⟨n', g', a', b', c', e', f', off'⟩, n, g, a, b, c, e, f, off⟩, (d.union_left left).union_right right⟩
  choose n g dn top val side same dT' using h
  have cL := cT.union (((x true).1.countable.union ((n true).valid.countable.union (g true).countable)).union
    ((x false).1.countable.union ((n false).valid.countable.union (g false).countable)))
  let R₀ (k : Bool) := (N k).sites ∪ (G k).sites
  let L₀ (k : Bool) := (X k).sites ∪ R₀ k
  let L := T ∪ (L₀ true ∪ L₀ false)
  have il (k) : L₀ k ⊆ L := by cases k; exacts [fun _ m => .inr (.inr m), fun _ m => .inr (.inl m)]
  have ir (k) : R₀ k ⊆ L := fun _ m => il k (.inr m)
  have ix (k) : (X k).sites ⊆ L := fun _ m => il k (.inl m)
  have dd : Disjoint (R₀ true) (R₀ false) := (dl.mono_left subset_union_right).mono_right subset_union_right
  have dg := (dd.mono_left subset_union_right).mono_right subset_union_right
  obtain ⟨σ, gen, rfl, far, near⟩ := ρ.exists_place (V := fun k => (G k).sites) dg (fun k => on_of_values (val k) (g k).countable (g k).kernel_on) side cL good
  have ⟨d₁, d₂, d₃⟩ := σ.apart
  have ⟨oN, oA, oC⟩ := σ.on_rest
  have aux := σ.aux.symm ▸ σ.over_aux
  let U₀ := σ.U true ∪ σ.U false ∪ σ.Q
  have cQ : (L ∪ U₀).Countable := cL.union (σ.countable.mono (union_subset_union_left σ.Q subset_union_left))
  have cw : σ.W.Countable := σ.countable.mono (subset_union_right.trans subset_union_left)
  have sep : Disjoint (L ∪ U₀) σ.W := (far.mono_right subset_union_left).union_left ((d₂.mono_right subset_union_left).union_left d₃.symm)
  obtain ⟨B, b, sub, db, source, rank, vb⟩ := exists_space (ℋ := 𝓛.toHuge) (u := u) aux oN oA cw cQ sep
  have hb : 𝓛.Holds u _ B := ⟨b, (source ▸ vb.reduces σ.N).isLattice⟩
  have ker {F} (o : On σ.Wᶜ F) : Fun.const E σ.N ⊓ (F ⊔ Fun.const E σ.N ⊓ σ.A) = Fun.const E σ.N ⊓ (F ⊔ σ.A) := by
    simpa only [sup_comm] using inf_sup_source ((Fun.const E).on oN) oA o
  have iu (k : Bool) : σ.U k ⊆ σ.U true ∪ σ.U false := by cases k; exacts [subset_union_right, subset_union_left]
  have oF (k) : On σ.Wᶜ (σ.F k) := On.compl (σ.on_side k).1 ((d₂.mono_left (iu k)).mono_right subset_union_left).symm
  have xs (k) : (X k).source = (N k).source := by simpa [top, inf_top_eq] using (same k).source
  let XA := (X true).sites ∪ (X false).sites
  let P₀ := (R₀ true ∪ R₀ false ∪ U₀) \ XA
  have ixA : XA ⊆ L := union_subset (ix true) (ix false)
  have ip : P₀ ⊆ L ∪ U₀ := sdiff_subset.trans (union_subset_union (union_subset (ir true) (ir false)) subset_rfl)
  have dbL : Disjoint L B.sites := db.mono_left subset_union_left
  have drb (k) : Disjoint (R₀ k) B.sites := dbL.mono_left (ir k)
  have dxb (k) := dbL.mono_left (ix k)
  have dtg (k) : Disjoint T (σ.U k) :=
    disjoint_left.2 fun _ m u => (dT' k).notMem_of_mem_left m (.inr (near k ⟨u, .inl m⟩))
  have dtq : Disjoint T σ.Q := (far.mono_left subset_union_left).mono_right subset_union_right
  have dtu : Disjoint T U₀ := ((dtg true).union_right (dtg false)).union_right dtq
  have dtp : Disjoint T P₀ := (((dT' true).union_right (dT' false)).union_right dtu).mono_right sdiff_subset
  have dtb : Disjoint T B.sites := dbL.mono_left subset_union_left
  have dxa : Disjoint XA B.sites := dbL.mono_left ixA
  have dxp : Disjoint XA P₀ := disjoint_left.2 fun _ m n => n.2 m
  have sideSub (k) : σ.U k ⊆ (X k).sites ∪ P₀ := by
    intro v u
    by_cases m : v ∈ XA
    · have gg := near k ⟨u, ixA m⟩
      cases k <;> rcases m with m | m
      · exact (dl.notMem_of_mem_left (.inl m) (.inr (.inr gg))).elim
      · exact .inl m
      · exact .inl m
      · exact (dl.notMem_of_mem_right (.inl m) (.inr (.inr gg))).elim
    · exact .inr ⟨.inr (.inl (iu k u)), m⟩
  have qsub : σ.Q ⊆ P₀ := fun _ m => ⟨.inr (.inr m), fun n => far.notMem_of_mem_left (ixA n) (.inr m)⟩
  have nn := (dd.mono_left subset_union_left).mono_right subset_union_left
  have ng : Disjoint ((N true).sites ∪ (N false).sites) ((G true).sites ∪ (G false).sites) :=
    ((dn true).union_right ((dd.mono_left subset_union_left).mono_right subset_union_right)).union_left
      (((dd.symm.mono_left subset_union_left).mono_right subset_union_right).union_right (dn false))
  have nl : (N true).sites ∪ (N false).sites ⊆ L :=
    union_subset (subset_union_left.trans (ir true)) (subset_union_left.trans (ir false))
  have nu : Disjoint ((N true).sites ∪ (N false).sites) (σ.U true ∪ σ.U false) :=
    disjoint_left.2 fun _ m t => ng.notMem_of_mem_left m (t.imp (fun q => near true ⟨q, nl m⟩) (fun q => near false ⟨q, nl m⟩))
  have nw := far.mono_left nl
  have nall := (nu.union_right (nw.mono_right subset_union_left)).union_right (nw.mono_right subset_union_right)
  refine ⟨B, P₀, fun k => (X k).source ⊓ 𝓛.emb u (σ.Y k), ⟨_, ?_, hb⟩, cQ.mono ip, db.symm.mono_right ip,
    by rw [Space.mul_sites]; exact (dtb.union_right dtp).union_left (dxa.union_right dxp), fun k => ?_, fun Z M z m i Λ l => ?_⟩
  · have ⟨a, f, r⟩ := Sys.over_sys.1 aux
    exact Sys.over_sys.2 ⟨a, (surface S j).field.inf (const_mem_field ..) f, by simpa [excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_idem] using r⟩
  · have oy := (𝓛.emb u).on (σ.on_side k).2
    have inc : σ.U k ∪ σ.W ∪ σ.Q ⊆ (X k).sites ∪ B.sites ∪ P₀ := by
      rintro _ ((m | m) | m)
      · exact (sideSub k m).imp_left Or.inl
      · exact .inl (.inr (sub m))
      · exact .inr (qsub m)
    have ins : (N k).sites ⊆ (N true).sites ∪ (N false).sites := by cases k; exacts [subset_union_right, subset_union_left]
    have inY := On.compl oy ((nall.mono_left ins).mono_right (union_subset_union (union_subset_union (iu k) subset_rfl) subset_rfl))
    have nb := (drb k).mono_left subset_union_left
    have gb := (drb k).mono_left subset_union_right
    exact ⟨inf_le_inf_left _ (source ▸ (𝓛.emb u).mono (gen k).le), by rw [Space.mul_sites]; exact Class.inf _ (On.inl (On.inl (x k).1.source_on)) (On.mono oy inc),
      ((gen k).congr p (σ.field k) (ker (oF k))).space p (mul_assoc (N k) .. ▸ (same k).mul (.refl b) (dxb k) (by rw [Space.mul_sites]; exact drb k))
        (n k).valid ((g k).mul b gb) (by rw [Space.mul_sites]; exact (dn k).union_right nb) (by simp [top, source, top_inf_eq]) ((val k).sup vb) inY (xs k)⟩
  replace oC := (𝓛.emb u).on oC
  have le : (X true * X false).source ⊓ 𝓛.emb u σ.C ≤ (X true * X false * B).source := inf_le_inf_left _ (source ▸ (𝓛.emb u).mono σ.le)
  have hx (k) : 𝓛.Holds u (D k * prod S j (s k)) (X k) := let ⟨v, _, m, e⟩ := x k; ⟨v, e ▸ m.mul (𝓛.isLattice_plain ..)⟩
  have dx : Disjoint (X true * X false).sites B.sites := by rw [Space.mul_sites]; exact dxa
  have hn := (n true).mul (n false) nn
  have v := ((val true).sup (val false)).sup vb
  have c := hn.lattice.mul (v.reduces σ.C).isLattice
  have w := ((same true).mul (same false) d (by simp only [Space.mul_sites]; exact dd)).mul (.refl b) dx
    (by simp only [Space.mul_sites]; exact (drb true).union_left (drb false))
  have := hn.valid.hasLim; have := v.hasLim
  rw [mul_mul_mul_comm, mul_assoc (N true * N false)] at w
  rw [Space.toSample₂, sampledSystem_mul hn.valid.source_on hn.valid.kernel_on (by rw [Space.mul_sites]; exact On.compl oC nall) fun z => by
    rw [Space.mul_sites]
    exact Class.sup _ (Class.sup _ (On.compl ((g true).kernel_on z) (ng.mono_right subset_union_left))
      (On.compl ((g false).kernel_on z) (ng.mono_right subset_union_right))) (On.compl (b.kernel_on z) (dbL.mono_left nl)),
    show (N true * N false).source = (X true * X false).source by simp [xs]] at c
  have eq := congrArg (Fun.const E σ.C ⊓ ·) (ker (Class.sup _ (oF true) (oF false)))
  simp only [← inf_assoc, inf_of_le_left ((Fun.const E).mono σ.le)] at eq
  have inc : σ.U true ∪ σ.U false ∪ σ.W ∪ σ.Q ⊆ XA ∪ B.sites ∪ P₀ := by
    rintro _ (((m | m) | m) | m)
    · exact (sideSub true m).imp_left fun q => Or.inl (Or.inl q)
    · exact (sideSub false m).imp_left fun q => Or.inl (Or.inr q)
    · exact .inl (.inr (sub m))
    · exact .inr (qsub m)
  have sx := (x true).1.mul (x false).1 d
  have sC : On ((X true * X false * B).sites ∪ P₀) ((X true * X false).source ⊓ 𝓛.emb u σ.C) :=
    Class.inf _ (On.inl (On.inl sx.source_on)) (On.mono oC inc)
  have dm : Disjoint M.sites ((X true * X false * B).sites ∪ P₀) :=
    ((((dT true).union_right (dT false)).union_right dtb).union_right dtp).mono_left i
  refine (exists_relations m (((hx true).mul (hx false) d).mul hb dx) ((w.sample_eq le).symm ▸ c) le sC dm (by
      rw [Sys.rank_mul, Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, eq, ← excess_eq_rank_sub_rank_inf₂, ← Sys.rank_sys, σ.top]; exact mul_pos ((od _).mul (od _)).pos (σ.over p e).pos) l).imp
      fun J h => ⟨h.1, fun v i => le_trans ?_ ((h.2 v i).trans_eq ?_)⟩
  · gcongr exc (_ ⊓ ?_) _ + _
    rw [Space.mul_source, ← inf_assoc, ← inf_assoc, inf_comm (X false).source]
    exact sup_le (inf_le_inf_left _ ((𝓛.emb u).mono (σ.mem _))) (inf_le_inf_left _ ((𝓛.emb u).mono (σ.mem _)))
  rw [← mul_assoc Z, mul_comm (Z * _), Sys.hull_mul_congr (const_mem ..) (z.mul ((od _).mul (od _))).source l eq, σ.top, mul_comm R, mul_assoc Z]

end RankTwoForms.Heights.Cuts

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
