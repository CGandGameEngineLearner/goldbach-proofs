import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderBlockCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitCopyCoherence.TopExtenderLimitCopyGraph
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitCopyCoherence.TopExtenderLimitCopyCoherence

theorem Conjectures.YesMetaSetTheory.SharpNondomesticLimitCopyCoherence :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let Index := {i : M.Domain // M.IsOrdinal i}
  let historyType := YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d Z
  let prefixType := YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d Z
  let coneType := YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I
  let mapType := YesMetaZFC.SetTheory.Internal.Smap_d I
  let squares (G G' H U : M.Domain) :=
    ∀ i j k l f s t, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f →
      entry i k H → entry j l H → entry i s U → entry j t U →
      ∃ g, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' k l g ∧
        ∀ x y a b, entry x y f → entry x a s → entry y b t → entry a b g
  let limitCopy (ω d N d' Y P P' H U t : M.Domain) :=
    mapType ω d d' N Y t ∧
      ∀ x y, entry x y t ↔ ∃ i k f g s a b,
        entry i k H ∧ entry i s U ∧ entry i f P ∧ entry k g P' ∧
        entry a x f ∧ entry a b s ∧ entry b y g
  let keeps (ω c₀ : M.Domain) (history : prefixType ω c₀) (H U t : M.Domain) :=
    ∀ (i k : Index) s x y, entry i.val k.val H → entry i.val s U →
      M.mem x (history.cut Z i) → M.mem y (history.cut Z k) → entry x y s → entry x y t
  (∀ {ω c₀ α T Q G E C β T' Q' G' E' C' d N W P d' Y S P' H U : M.Domain}
    (h : historyType ω c₀ α T Q G E C)
    (h' : historyType ω c₀ β T' Q' G' E' C')
    (lim : M.IsLimitOrdinal α)
    (cone : coneType ω α Q G d N W P) (other : coneType ω β Q' G' d' Y S P')
    (indices : M.IsSetFunctionFromTo I H α β) (function : M.IsSetFunction I U)
    (domain : M.IsDomainOf I α U)
    (elementary : ∀ i k s c X R b Y₀ S₀, entry i k H → entry i s U →
      entry i c Q → entry k b Q' →
      YesMetaZFC.SetTheory.Internal.Smdl_d I c X R →
      YesMetaZFC.SetTheory.Internal.Smdl_d I b Y₀ S₀ → mapType ω c b X Y₀ s)
    (commutes : squares G G' H U),
    ∃ t, limitCopy ω d N d' Y P P' H U t) ∧
  (∀ {ω c₀ α T Q G E C β T' Q' G' E' C' d N W P d' Y S P' H U
      ν J Λ F A ν' J' Λ' F' A' : M.Domain}
    (history : prefixType ω c₀)
    (h : historyType ω c₀ α T Q G E C)
    (h' : historyType ω c₀ β T' Q' G' E' C')
    (lim : M.IsLimitOrdinal α) (lim' : M.IsLimitOrdinal β)
    (left : coneType ω α Q G d N W P) (right : coneType ω β Q' G' d' Y S P')
    (mn : YesMetaZFC.SetTheory.Internal.Smem_d I d N W)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I d' Y S)
    (src : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν J N W)
    (dst : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν' J' Y S)
    (cof : M.IsCofinalOrdinalSequence I C α ν) (cof' : M.IsCofinalOrdinalSequence I C' β ν')
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν Λ N F)
    (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν' Λ' Y F')
    (trace : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d N F A)
    (trace' : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_d Y F' A')
    (sub : M.MemberSubset Λ N) (sub' : M.MemberSubset Λ' Y)
    (read : ∀ z, M.mem z A ↔ M.mem z N ∧ YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_accept_d E P z)
    (read' : ∀ z, M.mem z A' ↔ M.mem z Y ∧ YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_accept_d E' P' z)
    (rows : ∀ a V, entry a V F → YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_row_d N A a V)
    (rows' : ∀ a V, entry a V F' → YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_row_d Y A' a V)
    (fn : M.IsSetFunction I F) (fn' : M.IsSetFunction I F')
    (stages : ∀ i : Index, M.mem i.val α → entry i.val (history.stage i).code Q ∧
      entry i.val (history.stage i).critical C ∧ entry i.val (history.stage i).move E)
    (stages' : ∀ i : Index, M.mem i.val β → entry i.val (history.stage i).code Q' ∧
      entry i.val (history.stage i).critical C' ∧ entry i.val (history.stage i).move E')
    (indices : M.IsSetFunctionFromTo I H α β) (function : M.IsSetFunction I U)
    (domain : M.IsDomainOf I α U)
    (copies : ∀ (i k : Index) s, entry i.val k.val H → entry i.val s U →
      YesMetaZFC.SetTheory.LargeCardinal.Nd_top_payload_copy_d Z (history.stage i) (history.stage k) s)
    (commutes : squares G G' H U),
    ∃ t V V', limitCopy ω d N d' Y P P' H U t ∧
      entry ν ν' t ∧ entry Λ Λ' t ∧ entry F F' t ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nd_rank_cut_d N ν V ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nd_rank_cut_d Y ν' V' ∧ entry V V' t ∧
      (∀ x, M.mem x V ↔ ∃ i : Index, M.mem i.val α ∧ M.mem x (history.cut Z i)) ∧
      keeps ω c₀ history H U t) ∧
  (∀ {ω c₀ α β H U H' U' d N e Y P R t d' N' e' Y' P' R' t' V : M.Domain}
    (history : prefixType ω c₀)
    (lim' : M.IsOrdinal β)
    (small : limitCopy ω d N e Y P R H U t)
    (large : limitCopy ω d' N' e' Y' P' R' H' U' t')
    (cover : ∀ x, M.mem x V ↔ ∃ i : Index, M.mem i.val α ∧ M.mem x (history.cut Z i))
    (indices : M.IsSetFunctionFromTo I H α β) (domain : M.IsDomainOf I α U)
    (keepIndices : ∀ i k, entry i k H → entry i k H')
    (keepRows : ∀ i s, entry i s U → entry i s U')
    (copies : ∀ (i k : Index) s, entry i.val k.val H → entry i.val s U →
      YesMetaZFC.SetTheory.LargeCardinal.Nd_top_payload_copy_d Z (history.stage i) (history.stage k) s)
    (keepsSmall : keeps ω c₀ history H U t)
    (keepsLarge : keeps ω c₀ history H' U' t'),
    ∀ x y, M.mem x V → (entry x y t ↔ entry x y t')) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ω c₀ α T Q G E C β T' Q' G' E' C' d N W P d' Y S P' H U
      h h' lim cone other indices function domain elementary commutes
    obtain ⟨t, copy⟩ := YesMetaZFC.SetTheory.LargeCardinal.Nd_top_predicate_history_d.limit_copy_graph_l
      Z h h' lim cone other ⟨indices, function, domain, elementary, commutes⟩
    exact ⟨t, copy.map, copy.rows⟩
  · intro ω c₀ α T Q G E C β T' Q' G' E' C' d N W P d' Y S P' H U
      ν J Λ F A ν' J' Λ' F' A'
      history h h' lim lim' left right mn my src dst cof cof'
      family family' trace trace' sub sub' read read' rows rows' fn fn'
      stages stages' indices function domain copies commutes
    obtain ⟨t, V, V', copy, properties⟩ :=
      YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d.limit_copy_coherence_l
        Z history h h' lim lim' left right mn my src dst cof cof'
        family family' trace trace' sub sub' read read' rows rows' fn fn'
        stages stages' indices function domain copies commutes
    exact ⟨t, V, V', ⟨copy.map, copy.rows⟩, properties⟩
  · intro ω c₀ α β H U H' U' d N e Y P R t d' N' e' Y' P' R' t' V
      history lim' small large cover indices domain keepIndices keepRows copies keepsSmall keepsLarge
    exact YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d.limit_copy_restriction_l
      Z (P := P) (R := R) (P' := P') (R' := R') history lim'
      ⟨small.1, small.2⟩ ⟨large.1, large.2⟩ cover indices domain keepIndices keepRows
      copies keepsSmall keepsLarge
