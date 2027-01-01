import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullRankReplay.CollapsingOrderZeroTargetMeasureFunctionTransport
import YesMetaZFC.SetTheory.InnerModel.Separation.Bounded


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section
variable (p : Bool)

/-- The first coordinate is the point of the unary component and the second
is the function value. Both signs are read on the binary space itself. -/
private set_predicate Js_tn_value_d / js_tn_value_m[p] (z n κ E C s x) in M :=
  ⟪∃ t ∈ E, (∃ y ∈ κ, rd_entry0_sat_l(z, y, s) ∧ rd_entry0_sat_l(z, y, t)) ∧
    rd_entry0_sat_l(n, x, t) ∧ (if p then t ∈ C else ¬ t ∈ C)⟫

private theorem js_tn_value_delta_l {d} (z n κ E C s x : Term d) :
    (js_tn_value_m p z n κ E C s x).IsDelta0 := by
  cases p
  · exact .existsMem _ (.conj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
      (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))))
  · exact .existsMem _ (.conj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
      (.conj (rd_entry0_delta_l ..) (.mem ..)))

private set_predicate Js_tn_graph_pair_d / js_tn_graph_pair_m[p] (z n κ D E C q) in M :=
  ⟪∃ s ∈ D, ∃ x ∈ κ, kpair0_sat_l(q, s, x) ∧ Js_tn_value_d[p] (z, n, κ, E, C, s, x)⟫

private theorem js_tn_graph_pair_delta_l {d} (z n κ D E C q : Term d) :
    (js_tn_graph_pair_m p z n κ D E C q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (js_tn_value_delta_l p ..)))

private set_predicate Js_tn_fibers_d / js_tn_fibers_m[p] (z n κ D E V C) in M :=
  ⟪(∀ s ∈ D, ∃ x ∈ κ, Js_tn_value_d[p] (z, n, κ, E, C, s, x)) →
    (∀ s ∈ D, ∀ x ∈ κ, ∀ y ∈ κ,
      Js_tn_value_d[p] (z, n, κ, E, C, s, x) →
      Js_tn_value_d[p] (z, n, κ, E, C, s, y) → x = y) →
    ∀ A ∈ V,
      (∀ s ∈ A, ∀ x ∈ κ, ∀ y ∈ κ, Js_tn_value_d[p] (z, n, κ, E, C, s, x) →
        rd_entry0_sat_l(z, y, s) → x ∈ y) →
      ∃ β ∈ κ, ∃ B ∈ V, ∀ s ∈ D, s ∈ B ↔ s ∈ A ∧ Js_tn_value_d[p] (z, n, κ, E, C, s, β)⟫

private theorem js_tn_fibers_delta_l {d} (z n κ D E V C : Term d) :
    (js_tn_fibers_m p z n κ D E V C).IsDelta0 := by
  refine .imp (.forallMem _ (.existsMem _ (js_tn_value_delta_l p ..))) ?_
  refine .imp (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (js_tn_value_delta_l p ..) (.imp (js_tn_value_delta_l p ..) (.atom ..)))))) ?_
  refine .forallMem _ (.imp (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (js_tn_value_delta_l p ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))))) ?_)
  exact .existsMem _ (.existsMem _
    (.forallMem _ (.iff (.mem ..) (.conj (.mem ..) (js_tn_value_delta_l p ..)))))

end

private set_predicate Js_tn_constant_d / js_tn_constant_m (n x a) in M :=
  ⟪(∀ q ∈ a, ∃ i ∈ n, kpair0_sat_l(q, i, x)) ∧
    (∀ i ∈ n, rd_entry0_sat_l(i, x, a))⟫

private theorem js_tn_constant_delta_l {d} (n x a : Term d) :
    (js_tn_constant_m n x a).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (kpair0_delta_l ..))) (.forallMem _ (rd_entry0_delta_l ..))

private set_predicate Js_tn_top_d / js_tn_top_m (D V) in M :=
  ⟪∀ B ∈ V, B ⊆ D⟫

private theorem js_tn_top_delta_l {d} (D V : Term d) : (js_tn_top_m D V).IsDelta0 :=
  .forallMem _ (.atom ..)

private set_predicate Js_tn_column_d / js_tn_column_m (z n m κ F) in M :=
  ⟪∃ p ∈ F, ∃ u ∈ p, ∃ a ∈ u, ∃ v ∈ p, ∃ V ∈ v,
    kpair0_sat_l(p, a, V) ∧ Js_tn_constant_d(n, κ, a) ∧
    (∃ q ∈ F, ∃ w ∈ q, ∃ b ∈ w, ∃ t ∈ q, ∃ T ∈ t,
      kpair0_sat_l(q, b, T) ∧ Js_tn_constant_d(m, κ, b) ∧
      (∃ D ∈ V, ∃ E ∈ T, Js_tn_top_d(D, V) ∧ Js_tn_top_d(E, T) ∧
        (∀ C ∈ T, Js_tn_fibers_d[true] (z, n, κ, D, E, V, C) ∧
          Js_tn_fibers_d[false] (z, n, κ, D, E, V, C))))⟫

private theorem js_tn_column_delta_l {d} (z n m κ F : Term d) :
    (js_tn_column_m z n m κ F).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  refine .conj (kpair0_delta_l ..) (.conj (js_tn_constant_delta_l ..) ?_)
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  refine .conj (kpair0_delta_l ..) (.conj (js_tn_constant_delta_l ..) ?_)
  exact .existsMem _ (.existsMem _ (.conj (js_tn_top_delta_l ..) (.conj (js_tn_top_delta_l ..)
    (.forallMem _ (.conj (js_tn_fibers_delta_l true ..) (js_tn_fibers_delta_l false ..))))))

private theoremₛ js_tn_column_read_l {z n m κ F : M.Domain} :
    Js_tn_column_d z n m κ F ↔ ∃ a V b T D E,
      Rd_entry_d a V F ∧ Js_tn_constant_d n κ a ∧
      Rd_entry_d b T F ∧ Js_tn_constant_d m κ b ∧
      M.mem D V ∧ M.mem E T ∧ Js_tn_top_d D V ∧ Js_tn_top_d E T ∧
      ∀ C, M.mem C T → Js_tn_fibers_d true z n κ D E V C ∧ Js_tn_fibers_d false z n κ D E V C := by
  constructor
  · rintro ⟨p, hp, u, _, a, _, v, _, V, _, ha, ac,
      q, hq, w, _, b, _, t, _, T, _, hb, bc, D, hD, E, hE, dv, et, all⟩
    exact ⟨a, V, b, T, D, E, ⟨p, ha, hp⟩, ac, ⟨q, hb, hq⟩, bc, hD, hE, dv, et, all⟩
  · rintro ⟨a, V, b, T, D, E, ⟨p, ha, hp⟩, ac, ⟨q, hb, hq⟩, bc, hD, hE, dv, et, all⟩
    obtain_dep ⟨u, hu, hau⟩ := (kpair_union_l M ha a).mpr (Or.inl rfl)
    obtain_dep ⟨v, hv, hVv⟩ := (kpair_union_l M ha V).mpr (Or.inr rfl)
    obtain_dep ⟨w, hw, hbw⟩ := (kpair_union_l M hb b).mpr (Or.inl rfl)
    obtain_dep ⟨t, ht, hTt⟩ := (kpair_union_l M hb T).mpr (Or.inr rfl)
    exact ⟨p, hp, u, hu, a, hau, v, hv, V, hVv, ha, ac,
      q, hq, w, hw, b, hbw, t, ht, T, hTt, hb, bc, D, hD, E, hE, dv, et, all⟩

private set_predicate Js_tn_archive_d / js_tn_archive_m (z n m A) in M :=
  ⟪∀ r ∈ A, ∀ s ∈ r, ∀ ν ∈ s, ∀ t ∈ r, ∀ q ∈ t,
    ∀ u ∈ q, ∀ κ ∈ u, ∀ v ∈ q, ∀ F ∈ v,
    kpair0_sat_l(r, ν, q) → kpair0_sat_l(q, κ, F) → Js_tn_column_d(z, n, m, κ, F)⟫

private theorem js_tn_archive_delta_l {d} (z n m A : Term d) :
    (js_tn_archive_m z n m A).IsDelta0 := by
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_))))
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  exact .imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..) (js_tn_column_delta_l ..))

private theoremₛ js_tn_archive_read_l {z n m A : M.Domain} :
    Js_tn_archive_d z n m A ↔
      ∀ r ν κ F, M.mem r A → Rd_triple_d r ν κ F → Js_tn_column_d z n m κ F := by
  constructor
  · intro all r v κ F hr tag
    obtain_dep ⟨q, tail, head⟩ := tag
    obtain_dep ⟨s, hs, hv⟩ := (kpair_union_l M head v).mpr (Or.inl rfl)
    obtain_dep ⟨t, ht, hq⟩ := (kpair_union_l M head q).mpr (Or.inr rfl)
    obtain_dep ⟨u, hu, hκ⟩ := (kpair_union_l M tail κ).mpr (Or.inl rfl)
    obtain_dep ⟨w, hw, hF⟩ := (kpair_union_l M tail F).mpr (Or.inr rfl)
    exact all r hr s hs v hv t ht q hq u hu κ hκ w hw F hF head tail
  · intro all r hr s _ v _ t _ q _ u _ κ _ w _ F _ head tail
    exact all r v κ F hr ⟨q, tail, head⟩

include Z in
private theoremₛ js_tn_constant_graph_l {r x L : M.Domain} (hx : M.mem x L) :
    ∃ a, Fn0_d r L a ∧ Js_tn_constant_d r x a ∧
      ∀ i y, Rd_entry_d i y a ↔ M.mem i r ∧ y = x := by
  obtainₛ a, fn, read := ⟪r ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
  have af := fn0_of_function_l (ZF.modelsKP Z) fn
  refine ⟨a, af, ⟨?_, fun i hi => (read i x).mpr ⟨hi, rfl⟩⟩, read⟩
  intro q hq
  obtain_dep ⟨i, hi, y, _, tag⟩ := af.1 q hq
  exact ⟨i, hi, ((read i y).mp ⟨q, tag, hq⟩).2 ▸ tag⟩

include Z in
private theoremₛ js_tn_constant_fn_l {r x a L : M.Domain} (hx : M.mem x L)
    (constant : Js_tn_constant_d r x a) : Fn0_d r L a := by
  obtain_dep ⟨b, bf, _, read⟩ := js_tn_constant_graph_l Z (r := r) hx
  have same : b = a := by
    apply Z.1.eq_of_same_members
    intro q
    constructor
    · intro hq
      obtain_dep ⟨i, hi, y, _, tag⟩ := bf.1 q hq
      have eq := ((read i y).mp ⟨q, tag, hq⟩).2
      obtain_dep ⟨p, tag', hp⟩ := constant.2 i hi
      exact kpair_unique_l M Z.1 tag' (eq ▸ tag) ▸ hp
    · intro hq
      obtain_dep ⟨i, hi, tag⟩ := constant.1 q hq
      obtain_dep ⟨p, tag', hp⟩ := (read i x).mpr ⟨hi, rfl⟩
      exact kpair_unique_l M Z.1 tag' tag ▸ hp
  exact same ▸ bf

include Z in
private theoremₛ js_tn_decode_l
    {P z n m κ D E C : M.Domain} (p : Bool)
    (closed : Rd_closed_d P) (tr : M.TransitiveSet P)
    (hκ : M.mem κ P) (oκ : M.IsOrdinal κ) (hz : M.mem z κ) (hn : M.mem n κ)
    (single : M.MemberSubset n κ) (double : M.MemberSubset m κ)
    (hD : M.mem D P) (hE : M.mem E P) (hC : M.mem C P)
    (dSpace : Ep_space_d κ n D) (eSpace : Ep_space_d κ m E) (subC : M.MemberSubset C E)
    (total : ∀ s, M.mem s D → ∃ x, M.mem x κ ∧ Js_tn_value_d p z n κ E C s x)
    (unique : ∀ s, M.mem s D → ∀ x, M.mem x κ → ∀ y, M.mem y κ →
      Js_tn_value_d p z n κ E C s x → Js_tn_value_d p z n κ E C s y → x = y) :
    ∃ f, M.mem f P ∧ Fn0_d D κ f ∧
      ∀ s x, Rd_entry_d s x f ↔ M.mem s D ∧ M.mem x κ ∧ Js_tn_value_d p z n κ E C s x := by
  obtain_dep ⟨B, hBP, trB, κB, pairs⟩ := rd_kpair_bound_l (ZF.modelsKP Z) closed hκ oκ.transitive
  have boundFn {r s : M.Domain} (low : M.MemberSubset r κ) (fn : Fn0_d r κ s) :
      M.MemberSubset s B := by
    intro q hq
    obtain_dep ⟨i, hi, x, hx, pair⟩ := fn.1 q hq
    exact pairs i x q (low i hi) hx pair
  obtain_dep ⟨J, hJP, specJ⟩ := closed.union_l (ZF.modelsKP Z) hD hE
  obtain_dep ⟨T, hTP, specT⟩ := closed.union_l (ZF.modelsKP Z) hBP hJP
  have trT : M.TransitiveSet T := by
    intro s hs q hq
    apply (specT q).mpr
    refine Or.inl (((specT s).mp hs).elim (fun h => trB s h q hq) ?_)
    intro h
    exact ((specJ s).mp h).elim
      (fun hs => boundFn single ((dSpace s).mp hs) q hq)
      (fun hs => boundFn double ((eSpace s).mp hs) q hq)
  have κT : M.MemberSubset κ T := fun x hx => (specT x).mpr (.inl (κB x hx))
  have DT : M.MemberSubset D T := fun s hs => (specT s).mpr (.inr ((specJ s).mpr (.inl hs)))
  have ET : M.MemberSubset E T := fun s hs => (specT s).mpr (.inr ((specJ s).mpr (.inr hs)))
  obtain_dep ⟨K, hKP, trK, TK, all⟩ := rd_finite_bounded_l (ZF.modelsKP Z) closed hTP trT [D, E, C, κ] (by
    intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨hD, DT⟩
    · exact ⟨hE, ET⟩
    · exact ⟨hC, fun s hs => ET s (subC s hs)⟩
    · exact ⟨hκ, κT⟩)
  obtain_dep ⟨Q, hQP, product⟩ := closed.exists_l (ZF.modelsKP Z) .prod hD hκ hD
  obtain_dep ⟨L, hLP, trL, KL, pair⟩ := rd_kpair_bound_l (ZF.modelsKP Z) closed hKP trK
  obtain_dep ⟨U, hUP, trU, LU, hQU⟩ := rd_bounded_enclosed_l (ZF.modelsKP Z) closed hLP trL hQP (by
    intro q hq
    obtain_dep ⟨s, x, hs, hx, tag⟩ := (product q).mp hq
    exact pair s x q (TK s (DT s hs)) (TK x (κT x hx)) tag)
  let ρ : Env M 6 :=
    ⟨Fin.cases z (Fin.cases n (Fin.cases κ (Fin.cases D (Fin.cases E (fun _ => C))))), fun _ => κ⟩
  let matrix : Formula 1 7 :=
    js_tn_graph_pair_m p (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
  have closedMatrix : matrix.FreeClosed :=
    js_tn_graph_pair_m_freeClosed p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ[closedMatrix] matrix
    delta0 := deltaₛ js_tn_graph_pair_delta_l p .. }
  have land {x : M.Domain} (h : M.mem x K) : M.mem x U := LU x (KL x h)
  have params : ∀ i, M.mem (ρ.bound i) U :=
    Fin.cases (land (TK z (κT z hz))) (Fin.cases (land (TK n (κT n hn)))
      (Fin.cases (land (all κ (by simp))) (Fin.cases (land (all D (by simp)))
        (Fin.cases (land (all E (by simp))) (fun _ => land (all C (by simp)))))))
  have sat q : φ.toUnarySchema.denote ρ q ↔ Js_tn_graph_pair_d p z n κ D E C q :=
    readₛ js_tn_graph_pair_sat_l p Z.1 ..
  obtain_dep ⟨f, hf, read⟩ := rd_separation_l (ZF.modelsKP Z) closed tr hUP trU φ ρ params hQU
  have edges s x : Rd_entry_d s x f ↔ M.mem s D ∧ M.mem x κ ∧ Js_tn_value_d p z n κ E C s x := by
    constructor
    · rintro ⟨q, tag, hq⟩
      obtain_dep ⟨t, ht, y, hy, tag', val⟩ := (sat q).mp ((read q).mp hq).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      exact ⟨ht, hy, val⟩
    · rintro ⟨hs, hx, val⟩
      obtain ⟨q, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total s x
      exact ⟨q, tag, (read q).mpr ⟨(product q).mpr ⟨s, x, hs, hx, tag⟩,
        (sat q).mpr ⟨s, hs, x, hx, tag, val⟩⟩⟩
  have values s (hs : M.mem s D) : ∃ x, M.mem x κ ∧ Rd_entry_d s x f := by
    obtain_dep ⟨x, hx, val⟩ := total s hs
    exact ⟨x, hx, (edges s x).mpr ⟨hs, hx, val⟩⟩
  have functional s x y (sx : Rd_entry_d s x f) (sy : Rd_entry_d s y f) : x = y := by
    obtain ⟨hs, hx, vx⟩ := (edges s x).mp sx
    obtain ⟨_, hy, vy⟩ := (edges s y).mp sy
    exact unique s hs x hx y hy vx vy
  have rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) f := fun q hq => by
    obtain_dep ⟨s, x, _, _, tag⟩ := (product q).mp ((read q).mp hq).1
    exact ⟨s, x, tag⟩
  refine ⟨f, hf, fn0_of_function_l (ZF.modelsKP Z) ⟨⟨rel, functional⟩, ?_, values⟩, edges⟩
  exact fun s => ⟨fun hs => (values s hs).imp (fun _ => And.right),
    fun ⟨x, sx⟩ => ((edges s x).mp sx).1⟩

/-- Press down in the original short fragment. The last-coordinate pullback
of the principal singleton forces the appended coordinate to equal β. -/
private theoremₛ js_tn_press_down_l {N : Structure.{u}}
    (J : kpair_convention_l.Interpretation N) (ext : Extensional N)
    (pairEntry : ∀ a b R : N.Domain, Rd_entry_d a b R → N.PairMember J a b R)
    {w k l G n m z a V D A f : N.Domain} (short : Ex_short_d J w k l G)
    (hn : N.mem n w) (hm : N.mem m w) (succ : N.SuccessorOf m n)
    (fa : Fn0_d n l a) (edge : Rd_entry_d a V G) (seed : Rd_entry_d z k a)
    (space : ∀ s, N.mem s D ↔ Fn0_d n k s)
    (constant : ∀ R x, N.mem x R →
      ∃ q, Fn0_d n R q ∧ ∀ i y, Rd_entry_d i y q ↔ N.mem i n ∧ y = x)
    (identity : ∃ q, Fn0_d n m q ∧ ∀ i, N.mem i n → Rd_entry_d i i q)
    (singleton : ∀ t, ∃ Q, ∀ s, N.mem s Q ↔ s = t)
    (fiber : ∀ β, ∃ C, ∀ s, N.mem s C ↔ N.mem s A ∧ Rd_entry_d s β f)
    (ff : Fn0_d D k f) (hA : N.mem A V)
    (reg : ∀ s, N.mem s A → ∀ x y, Rd_entry_d s x f → Rd_entry_d z y s → N.mem x y) :
    ∃ β, N.mem β k ∧ ∃ C, N.mem C V ∧
      ∀ s, N.mem s C ↔ N.mem s A ∧ Rd_entry_d s β f := by
  obtain_dep ⟨r, b, W, β, H, _, succ', fb, ab, last, hβ, bW, hH, point⟩ :=
    short.normal n a V D f z k A hn fa edge space ff seed hA reg
  have sameArity : r = m := ext.eq_of_same_members r m (fun i => (succ' i).trans (succ i).symm)
  subst r
  have vm := short.measures.at_l ext edge fa space
  obtain_dep ⟨r, B, _, fit, bs, wm⟩ := short.measures.measure b W bW
  have er := fit.domain_eq_l ext fb
  subst r
  have kl : N.MemberSubset k l := short.length.transitive k short.above
  obtain_dep ⟨aβ, small, readβ⟩ := constant k β hβ
  have aβl := small.mono_target_l kl
  obtain_dep ⟨Vβ, edgeβ⟩ := short.measures.total n aβ hn aβl
  obtain_dep ⟨Q, sing⟩ := singleton aβ
  have qVβ : N.mem Q Vβ := (short.principal n aβ Vβ hn small edgeβ Q).mpr
    ⟨(fun s hs => ((sing s).mp hs).symm ▸ small), (sing aβ).mpr rfl⟩
  obtain_dep ⟨q₁, fq₁, read₁⟩ := constant m n succ.predecessor_mem
  have endSupport : Cp0_d n m l q₁ b aβ := by
    refine ⟨aβl, fun i hi => ⟨n, succ.predecessor_mem, β, kl β hβ, ?_, last, ?_⟩⟩
    · exact (read₁ i n).mpr ⟨hi, rfl⟩
    · exact (readβ i β).mpr ⟨hi, rfl⟩
  obtain_dep ⟨Q', pullQ, lawQ⟩ : ∃ Q', Es_pull_d n m k q₁ Q Q' ∧
      (N.mem Q' W ↔ N.mem Q Vβ) :=
    short.coherent n m q₁ b aβ Vβ W Q hn hm fq₁ fb endSupport
      (pairEntry b W G bW) (pairEntry aβ Vβ G edgeβ)
      (fun s hs => ((sing s).mp hs).symm ▸ small)
  obtain_dep ⟨J₀, hJ₀, jH, jQ⟩ := wm.1.2.2.2 H Q' hH (lawQ.mpr qVβ)
  obtain_dep ⟨q₀, fq₀, read₀⟩ := identity
  have restrictFirst {K t s : N.Domain} (ft : Fn0_d n K t) (ts : N.MemberSubset t s) :
      Cp0_d n m K q₀ s t := by
    refine ⟨ft, fun i hi => ?_⟩
    obtain_dep ⟨x, hx, p, tag, hp⟩ := ft.2.1 i hi
    exact ⟨i, (succ i).mpr (.inl hi), x, hx, read₀ i hi, ⟨p, tag, ts p hp⟩, ⟨p, tag, hp⟩⟩
  obtain_dep ⟨C, spec⟩ := fiber β
  have cSpace s (hs : N.mem s C) : Fn0_d n k s :=
    (space s).mp (vm.1.1 A hA s ((spec s).mp hs).1)
  obtain_dep ⟨C', pullC, lawC⟩ : ∃ C', Es_pull_d n m k q₀ C C' ∧
      (N.mem C' W ↔ N.mem C V) :=
    short.coherent n m q₀ b a V W C hn hm fq₀ fb (restrictFirst fa ab)
      (pairEntry b W G bW) (pairEntry a V G edge) cSpace
  have cInSpace : N.MemberSubset C' B :=
    fun s hs => (bs s).mpr ((pullC s).mp hs).1
  have jInC : N.MemberSubset J₀ C' := by
    intro s hs
    have fs := (bs s).mp (wm.1.1 J₀ hJ₀ s hs)
    obtain_dep ⟨t, ht, ts, x, _, tx, sx⟩ := point s (jH s hs)
    obtain_dep ⟨_, tβ, htβ, lastComp⟩ := (pullQ s).mp (jQ s hs)
    have eq := (sing tβ).mp htβ
    subst tβ
    have hz := (fa.bound_l seed).1
    have snβ := (lastComp.value_l fq₁ fs ((read₁ z n).mpr ⟨hz, rfl⟩)).mp
      ((readβ z β).mpr ⟨hz, rfl⟩)
    have same := fs.2.2 n succ.predecessor_mem x (ff.bound_l tx).2 β hβ sx snβ
    have htC := (spec t).mpr ⟨ht, same ▸ tx⟩
    exact (pullC s).mpr ⟨fs, t, htC, restrictFirst (cSpace t htC) ts⟩
  have hC' : N.mem C' W := wm.1.2.2.1 J₀ C' hJ₀ jInC cInSpace
  exact ⟨β, hβ, C, lawC.mp hC', spec⟩

include Z in
private theoremₛ js_tn_fiber_source_l
    {P A f β : M.Domain} (closed : Rd_closed_d P) (hA : M.mem A P) (hf : M.mem f P)
    (hβ : M.mem β P) :
    ∃ C, M.mem C P ∧ ∀ s, M.mem s C ↔ M.mem s A ∧ Rd_entry_d s β f := by
  obtain_dep ⟨R, hR, readR⟩ := closed.exists_l (ZF.modelsKP Z) .fiber hf hβ hf
  obtain_dep ⟨B, hB, readB⟩ := closed.exists_l (ZF.modelsKP Z) .diff hA hR hA
  obtain_dep ⟨C, hC, readC⟩ := closed.exists_l (ZF.modelsKP Z) .diff hA hB hA
  refine ⟨C, hC, fun s => ?_⟩
  have rb : M.mem s B ↔ M.mem s A ∧ ¬ M.mem s R := readB s
  have rc : M.mem s C ↔ M.mem s A ∧ ¬ M.mem s B := readC s
  rw [rc, rb, readR s]
  exact ⟨fun ⟨ha, no⟩ => ⟨ha, Classical.byContradiction (fun nh => no ⟨ha, nh⟩)⟩,
    fun ⟨ha, edge⟩ => ⟨ha, fun h => h.2 edge⟩⟩

private theoremₛ js_tn_local_column_l
    {ω z n m κ P R d L G F : M.Domain} (hω : M.IsOmega ω)
    (hz : M.mem z ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (hz₁ : M.mem z n) (succ : M.SuccessorOf m n)
    (tr : M.TransitiveSet P) (closed : Rd_closed_d P) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P R)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L G)
    (included : ∀ a V, Rd_entry_d a V G → Rd_entry_d a V F) :
    Js_tn_column_d z n m κ F := by
  obtain_dep ⟨hωP, hκP, hLP, hGP, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨d, model⟩).mp loc
  let nx : Nonempty {a // M.mem a P} := ⟨⟨ω, hωP⟩⟩
  let N := rt_model_l P nx
  let w : N.Domain := ⟨ω, hωP⟩
  let k : N.Domain := ⟨κ, hκP⟩
  let l : N.Domain := ⟨L, hLP⟩
  let g : N.Domain := ⟨G, hGP⟩
  have pair a b (ha : M.mem a P) (hb : M.mem b P) :
      ∃ q, M.mem q P ∧ Pair_d M q a b := closed.exists_l (ZF.modelsKP Z) .pair ha hb ha
  have union a (ha : M.mem a P) : ∃ q, M.mem q P ∧ M.IsUnionOf q a :=
    closed.exists_l (ZF.modelsKP Z) .union ha ha ha
  let J := rt_pair_l tr nx Z.1 pair
  let env : Env N 4 := ⟨Fin.cases g (Fin.cases l (Fin.cases k (fun _ => w))), fun _ => w⟩
  have ext := rt_model_ext_l Z.1 tr nx
  have short : Ex_short_d J w k l g :=
    (ex_short_sat_l J ext env (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  have oκ := (loc.ordinals_l (ZF.modelsKP Z) tr ⟨d, model⟩).1
  have low r (hr : M.mem r ω) : M.mem r κ := oκ.transitive ω short.uncountable r hr
  have sub r (hr : M.mem r ω) : M.MemberSubset r κ := fun x hx =>
    oκ.transitive r (low r hr) x hx
  have finite {r B f : M.Domain} (hr : M.mem r ω) (hB : M.mem B P) (ff : Fn0_d r B f) : M.mem f P :=
    sc_finite_function_l (ZF.modelsKP Z) hω tr pair union hωP (tr B hB) hr ff
  have component (r : M.Domain) (hr : M.mem r ω) :
      ∃ a V D : N.Domain, Fn0_d (⟨r, tr ω hωP r hr⟩ : N.Domain) l a ∧
        Rd_entry_d a V g ∧ Js_tn_constant_d r κ a.val ∧
        (∀ s : N.Domain, N.mem s D ↔ Fn0_d (⟨r, tr ω hωP r hr⟩ : N.Domain) k s) ∧
        Ep_space_d κ r D.val ∧ N.mem D V ∧ Js_tn_top_d D.val V.val := by
    obtain_dep ⟨a, af, ac, _⟩ := js_tn_constant_graph_l Z (r := r) short.above
    let a' : N.Domain := ⟨a, finite hr hLP af⟩
    let r' : N.Domain := ⟨r, tr ω hωP r hr⟩
    have fit : Fn0_d r' l a' := (rt_fn_l tr nx Z.1 r' l a').mpr af
    obtain_dep ⟨V, edge⟩ := short.measures.total r' a' hr fit
    obtain_dep ⟨r₀, D, _, fit₀, space, maximal⟩ := short.measures.measure a' V edge
    have same := fit₀.domain_eq_l ext fit
    subst r₀
    have ambient : Ep_space_d κ r D.val := by
      intro s
      refine ⟨fun hs => ?_, fun fs => ?_⟩
      · let s' : N.Domain := ⟨s, tr D.val D.property s hs⟩
        exact (rt_fn_l tr nx Z.1 r' k s').mp ((space s').mp hs)
      · let s' : N.Domain := ⟨s, finite hr hκP fs⟩
        exact (space s').mpr ((rt_fn_l tr nx Z.1 r' k s').mpr fs)
    refine ⟨a', V, D, fit, edge, ac, space, ambient, maximal.1.2.1, ?_⟩
    intro B hB x hx
    let B' : N.Domain := ⟨B, tr V.val V.property B hB⟩
    exact maximal.1.1 B' hB ⟨x, tr B B'.property x hx⟩ hx
  obtain_dep ⟨a, V, D, fit, edge, ac, space, dSpace, hDV, dv⟩ := component n hn
  obtain_dep ⟨b, T, E, _, edge₂, bc, _, eSpace, hET, et⟩ := component m hm
  let n' : N.Domain := ⟨n, tr ω hωP n hn⟩
  let m' : N.Domain := ⟨m, tr ω hωP m hm⟩
  let z' : N.Domain := ⟨z, tr ω hωP z hz⟩
  have hnN : N.mem n' w := hn
  have hmN : N.mem m' w := hm
  have succN := (rt_successor_l tr nx Z.1 m' n').mpr succ
  have az := (rt_entry_l tr nx Z.1 z' k a).mpr (ac.2 z hz₁)
  have pairEntry (a b R : N.Domain) (h : Rd_entry_d a b R) : N.PairMember J a b R := by
    obtain_dep ⟨p, tag, hp⟩ := h
    have code : J.Codes p a b := tag
    exact ⟨p, code, hp⟩
  have constant (R x : N.Domain) (hx : N.mem x R) :
      ∃ q : N.Domain, Fn0_d n' R q ∧ ∀ i y, Rd_entry_d i y q ↔ N.mem i n' ∧ y = x := by
    obtain_dep ⟨q, fq, _, read⟩ := js_tn_constant_graph_l Z (r := n) hx
    let q' : N.Domain := ⟨q, finite hn R.property fq⟩
    exact ⟨q', (rt_fn_l tr nx Z.1 n' R q').mpr fq, fun i y =>
      (rt_entry_l tr nx Z.1 i y q').trans ((read i.val y.val).trans
        (and_congr_right fun _ => ⟨Subtype.ext, congrArg Subtype.val⟩))⟩
  have identity : ∃ q : N.Domain, Fn0_d n' m' q ∧ ∀ i, N.mem i n' → Rd_entry_d i i q := by
    obtain_dep ⟨q, fq, read⟩ := fn0_identity_l (ZF.modelsKP Z) n
    have fq' := fq.mono_target_l (fun i hi => (succ i).mpr (.inl hi))
    let q' : N.Domain := ⟨q, finite hn m'.property fq'⟩
    exact ⟨q', (rt_fn_l tr nx Z.1 n' m' q').mpr fq',
      fun i hi => (rt_entry_l tr nx Z.1 i i q').mpr ((read i.val i.val).mpr ⟨hi, rfl⟩)⟩
  have singleton (s : N.Domain) : ∃ Q : N.Domain, ∀ t, N.mem t Q ↔ t = s := by
    obtain_dep ⟨Q, hQ, spec⟩ := pair s.val s.val s.property s.property
    exact ⟨⟨Q, hQ⟩, fun t => (spec t.val).trans
      ⟨fun h => Subtype.ext (h.elim id id), fun h => Or.inl (congrArg Subtype.val h)⟩⟩
  have fibers p C (hC : M.mem C T.val) : Js_tn_fibers_d p z n κ D.val E.val V.val C := by
    intro total unique A hA reg
    obtain_dep ⟨f, hfP, ff, read⟩ := js_tn_decode_l Z p closed tr hκP oκ
      (low z hz) (low n hn) (sub n hn) (sub m hm) D.property E.property
      (tr T.val T.property C hC) dSpace eSpace (fun s hs => et C hC s hs) total
      (fun s hs x hx y hy vx vy => Z.1.eq_of_same_members x y (unique s hs x hx y hy vx vy))
    let A' : N.Domain := ⟨A, tr V.val V.property A hA⟩
    let f' : N.Domain := ⟨f, hfP⟩
    have fn := (rt_fn_l tr nx Z.1 D k f').mpr ff
    have fiber (β : N.Domain) :
        ∃ B : N.Domain, ∀ s, N.mem s B ↔ N.mem s A' ∧ Rd_entry_d s β f' := by
      obtain_dep ⟨B, hB, spec⟩ := js_tn_fiber_source_l Z closed A'.property hfP β.property
      exact ⟨⟨B, hB⟩, fun s => (spec s.val).trans (and_congr_right fun _ =>
        (rt_entry_l tr nx Z.1 s β f').symm)⟩
    obtain_dep ⟨β, hβ, B, hB, spec⟩ :=
      js_tn_press_down_l J ext pairEntry (n := n') (m := m') (z := z') (A := A') (f := f')
        short hnN hmN succN fit edge az space constant identity singleton fiber fn hA
        (fun s hs x y sx sy => by
          have vx := (read s.val x.val).mp ((rt_entry_l tr nx Z.1 s x f').mp sx)
          have sy' := (rt_entry_l tr nx Z.1 z' y s).mp sy
          exact reg s.val hs x.val vx.2.1 y.val (((dSpace s.val).mp vx.1).bound_l sy').2 vx.2.2 sy')
    refine ⟨β.val, hβ, B.val, hB, fun s hs => ?_⟩
    let s' : N.Domain := ⟨s, tr D.val D.property s hs⟩
    exact (spec s').trans (and_congr_right fun _ =>
      (rt_entry_l tr nx Z.1 s' β f').trans ((read s β.val).trans
        ⟨fun h => h.2.2, fun h => ⟨hs, hβ, h⟩⟩))
  exact js_tn_column_read_l.mpr ⟨a.val, V.val, b.val, T.val, D.val, E.val,
    included a.val V.val ((rt_entry_l tr nx Z.1 a V g).mp edge), ac,
    included b.val T.val ((rt_entry_l tr nx Z.1 b T g).mp edge₂), bc, hDV, hET, dv, et,
    fun C hC => ⟨fibers true C hC, fibers false C hC⟩⟩

private theoremₛ js_tn_image_column_l
    {ω z n m μ k X E₀ A₀ Y E₁ B₀ j row ν F : M.Domain}
    (hω : M.IsOmega ω) (hz : M.mem z ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (hz₁ : M.mem z n) (succ : M.SuccessorOf m n)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (archiveEdge : Rd_entry_d A₀ B₀ j)
    (geometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀)
    (rowMem : M.mem row B₀) (tag : Rd_triple_d row ν μ F) :
    Js_tn_column_d z n m μ F := by
  have old : Js_tn_archive_d z n m A₀ := by
    apply js_tn_archive_read_l.mpr
    intro r v κ G hr tagged
    obtain_dep ⟨P, R, d, L, G₀, tr, closed, model, loc, included⟩ := geometry r v κ G hr tagged
    exact js_tn_local_column_l Z hω hz hn hm hz₁ succ tr closed model loc included
  have ωμ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hω emb trX trY crit
  have fixed i (hi : M.mem i ω) := crit.fixed i (crit.ordinal.transitive ω ωμ i hi)
  let env (A : M.Domain) : Env M 4 :=
    ⟨Fin.cases A (Fin.cases z (Fin.cases n (fun _ => m))), fun _ => A⟩
  let φ : Formula 1 4 := js_tn_archive_m (.bound 1) (.bound 2) (.bound 3) .newest
  have sat (A : M.Domain) : Formula.satisfies (env A) φ ↔ Js_tn_archive_d z n m A :=
    js_tn_archive_sat_l Z.1 (env A) (.bound 1) (.bound 2) (.bound 3) .newest
  have closed : φ.FreeClosed := js_tn_archive_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have transfer := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω emb trX trY φ closed (js_tn_archive_delta_l ..)
    (env A₀) (env B₀) (Fin.cases archiveEdge (Fin.cases (fixed z hz) (Fin.cases (fixed n hn) (fun _ => fixed m hm))))
  exact js_tn_archive_read_l.mp ((sat B₀).mp (transfer.mp ((sat A₀).mpr old))) row ν μ F rowMem tag

include Z in
private theoremₛ js_tn_two_point_l {z n m κ y x : M.Domain}
    (two : ∀ j, M.mem j m ↔ j = z ∨ j = n) (distinct : z ≠ n)
    (hy : M.mem y κ) (hx : M.mem x κ) :
    ∃ t, Fn0_d m κ t ∧ Rd_entry_d z y t ∧ Rd_entry_d n x t := by
  obtainₛ t, ht, read := ⟪j ∈ m ↦ v ∈ κ | (j = z ∧ v = y) ∨ (j = n ∧ v = x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro j hj
    rcases (two j).mp hj with rfl | rfl
    · exact ⟨y, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨x, Or.inr ⟨rfl, rfl⟩⟩
  case unique =>
    intro j _ v w hv hw
    rcases hv with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;> rcases hw with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
    · rfl
    · exact (distinct (hv.symm.trans hw)).elim
    · exact (distinct (hw.symm.trans hv)).elim
    · rfl
  case bound => exact fun _ _ _ h => h.elim (fun h => h.2.symm ▸ hy) (fun h => h.2.symm ▸ hx)
  exact ⟨t, fn0_of_function_l (ZF.modelsKP Z) ht,
    (read z y).mpr ⟨(two z).mpr (.inl rfl), .inl ⟨rfl, rfl⟩⟩,
    (read n x).mpr ⟨(two n).mpr (.inr rfl), .inr ⟨rfl, rfl⟩⟩⟩

private set_predicate Js_tn_code_d / js_tn_code_m (z n κ f t) in M :=
  ⟪∃ y ∈ κ, ∃ x ∈ κ, rd_entry0_sat_l(z, y, t) ∧
    rd_entry0_sat_l(n, x, t) ∧ rd_entry0_sat_l(y, x, f)⟫

private theorem js_tn_code_delta_l {d} (z n κ f t : Term d) :
    (js_tn_code_m z n κ f t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

/-- Code the actual target graph and use the binary component's decision.
Either sign recovers the same graph on the unary component. -/
private theoremₛ js_tn_actual_normal_l
    {ω K Y S z n m κ D E V T π W : M.Domain} (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (hz₁ : M.mem z n) (two : ∀ j, M.mem j m ↔ j = z ∨ j = n) (distinct : z ≠ n)
    (hκ : M.mem κ Y) (hz : M.mem z Y) (hn : M.mem n Y) (hE : M.mem E Y) (hW : M.mem W Y)
    (dSpace : Ep_space_d κ n D) (eSpace : Ep_space_d κ m E)
    (vBounds : Js_tn_top_d D V) (ultra : Sf_ultra_d Y E T)
    (coord : Ep_coord_d κ D z π) (push : Ed_push_d D κ V π W)
    (tests : ∀ C, M.mem C T → Js_tn_fibers_d true z n κ D E V C ∧
      Js_tn_fibers_d false z n κ D E V C) :
    Nm_normal_d (M := rt_model_l Y ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨W, hW⟩ := by
  let nx : Nonempty {x // M.mem x Y} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l Y nx
  let tr := target.transitive
  let k : N.Domain := ⟨κ, hκ⟩
  obtain_dep ⟨_, model⟩ := target.code
  intro A f hA hf regressive
  have fn := (rt_fn_l tr nx Z.1 k k f).mp hf
  obtain_dep ⟨aBound, A₀, hA₀, pullA⟩ := (push A.val).mp hA
  let ρ : Env M 4 := ⟨Fin.cases z (Fin.cases n (Fin.cases κ (fun _ => f.val))), fun _ => κ⟩
  let matrix : Formula 1 5 := js_tn_code_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  have closedMatrix : matrix.FreeClosed := js_tn_code_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  let φ : UnarySchema 4 := { code := closedₛ[closedMatrix] matrix }
  have sat t : φ.denote ρ t ↔ Js_tn_code_d z n κ f.val t := readₛ js_tn_code_sat_l Z.1 ..
  obtain_dep ⟨C, hCY, raw⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega tr model target.theory φ
    (by simp only [schema_read, φ, matrix]; exact js_tn_code_delta_l ..)
    ρ (Fin.cases hz (Fin.cases hn (Fin.cases hκ (fun _ => f.property)))) hE
  have read t : M.mem t C ↔ M.mem t E ∧ Js_tn_code_d z n κ f.val t :=
    (raw t).trans (and_congr_right fun _ => sat t)
  have subC : M.MemberSubset C E := fun t ht => ((read t).mp ht).1
  have codeValue {t y x : M.Domain} (ht : M.mem t E) (hy : M.mem y κ) (hx : M.mem x κ)
      (ty : Rd_entry_d z y t) (tx : Rd_entry_d n x t) : M.mem t C ↔ Rd_entry_d y x f.val := by
    constructor
    · intro h
      obtain_dep ⟨_, u, _, v, _, tu, tv, uv⟩ := (read t).mp h
      have ft := fn0_function_l (ZF.modelsKP Z) ((eSpace t).mp ht)
      have eu := ft.1.2 z u y tu ty
      have ev := ft.1.2 n v x tv tx
      exact eu ▸ ev ▸ uv
    · intro yx
      exact (read t).mpr ⟨ht, y, hy, x, hx, ty, tx, yx⟩
  have pullAt {s y : M.Domain} (hs : M.mem s D) (sy : Rd_entry_d z y s) :
      M.mem s A₀ ↔ M.mem y A.val := by
    constructor
    · intro hsA
      obtain_dep ⟨_, u, hu, su⟩ := (pullA s).mp hsA
      have eq := (fn0_function_l (ZF.modelsKP Z) ((dSpace s).mp hs)).1.2 z u y ((coord.2 s u).mp su).2 sy
      exact eq ▸ hu
    · intro hy
      exact (pullA s).mpr ⟨hs, y, hy, (coord.2 s y).mpr ⟨hs, sy⟩⟩
  have test (p : Bool) (H : M.Domain) (testH : Js_tn_fibers_d p z n κ D E V H)
      (sign : ∀ t, M.mem t E → ((if p then M.mem t H else ¬ M.mem t H) ↔ M.mem t C)) :
      ∃ β, M.mem β κ ∧ ∃ B, M.mem B V ∧ ∀ s y, M.mem s D → Rd_entry_d z y s →
        (M.mem s B ↔ M.mem s A₀ ∧ Rd_entry_d y β f.val) := by
    have value {s y x : M.Domain} (hs : M.mem s D) (sy : Rd_entry_d z y s) (hx : M.mem x κ) :
        Js_tn_value_d p z n κ E H s x ↔ Rd_entry_d y x f.val := by
      have hy := (((dSpace s).mp hs).bound_l sy).2
      constructor
      · rintro ⟨t, ht, ⟨u, hu, su, tu⟩, tx, hsign⟩
        have same := (fn0_function_l (ZF.modelsKP Z) ((dSpace s).mp hs)).1.2 z u y su sy
        subst u
        exact (codeValue ht hu hx tu tx).mp ((sign t ht).mp hsign)
      · intro yx
        obtain_dep ⟨t, ft, ty, tx⟩ := js_tn_two_point_l Z two distinct hy hx
        have ht := (eSpace t).mpr ft
        exact ⟨t, ht, ⟨y, hy, sy, ty⟩, tx, (sign t ht).mpr ((codeValue ht hy hx ty tx).mpr yx)⟩
    have total s (hs : M.mem s D) : ∃ x, M.mem x κ ∧ Js_tn_value_d p z n κ E H s x := by
      obtain_dep ⟨y, hy, sy⟩ := ((dSpace s).mp hs).2.1 z hz₁
      obtain_dep ⟨x, hx, yx⟩ := fn.2.1 y hy
      exact ⟨x, hx, (value hs sy hx).mpr yx⟩
    have unique s (hs : M.mem s D) x (hx : M.mem x κ) y (hy : M.mem y κ)
        (vx : Js_tn_value_d p z n κ E H s x) (vy : Js_tn_value_d p z n κ E H s y) :
        ∀ u, M.mem u x ↔ M.mem u y := by
      obtain_dep ⟨u, _, su⟩ := ((dSpace s).mp hs).2.1 z hz₁
      have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 u x y ((value hs su hx).mp vx) ((value hs su hy).mp vy)
      subst y
      exact fun _ => Iff.rfl
    obtain_dep ⟨β, hβ, B, hB, spec⟩ := testH total unique A₀ hA₀ (fun s hs x hx y hy vx sy => by
      have hsD := vBounds A₀ hA₀ s hs
      have hyA := (pullAt hsD sy).mp hs
      let y' : N.Domain := ⟨y, tr κ hκ y hy⟩
      let x' : N.Domain := ⟨x, tr κ hκ x hx⟩
      exact regressive y' x' hyA ((rt_entry_l tr nx Z.1 y' x' f).mpr ((value hsD sy hx).mp vx)))
    exact ⟨β, hβ, B, hB, fun s y hs sy => (spec s hs).trans (and_congr_right fun _ => value hs sy hβ)⟩
  let ψ : UnarySchema 1 := { code := closedₛ .neg (.mem .newest (.bound 1)) }
  let η : Env M 1 := ⟨fun _ => C, fun _ => E⟩
  have notC t : ψ.denote η t ↔ ¬ M.mem t C := by
    simp only [ψ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff] <;> rfl
  obtain_dep ⟨H, hHY, comp⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega tr model target.theory ψ
    (by simp only [schema_read, ψ]; exact .neg (.mem ..)) η (fun _ => hCY) hE
  have complement t : M.mem t H ↔ M.mem t E ∧ ¬ M.mem t C :=
    (comp t).trans (and_congr_right fun _ => notC t)
  obtain_dep ⟨β, hβ, B, hB, spec⟩ :
      ∃ β, M.mem β κ ∧ ∃ B, M.mem B V ∧ ∀ s y, M.mem s D → Rd_entry_d z y s →
        (M.mem s B ↔ M.mem s A₀ ∧ Rd_entry_d y β f.val) := by
    rcases ultra.decides C H hCY subC hHY complement with hC | hH
    · exact test true C (tests C hC).1 (fun _ _ => Iff.rfl)
    · exact test false H (tests H hH).2 (fun t ht => ⟨fun no =>
        Classical.byContradiction (fun h => no ((complement t).mpr ⟨ht, h⟩)),
        fun yes h => ((complement t).mp h).2 yes⟩)
  have βY := tr κ hκ β hβ
  let β' : N.Domain := ⟨β, βY⟩
  let ε : Env M 2 := ⟨Fin.cases β (fun _ => f.val), fun _ => κ⟩
  let χ : UnarySchema 2 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  have edge x : χ.denote ε x ↔ Rd_entry_d x β f.val := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨B₁, hB₁, raw₁⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega tr model target.theory χ
    (by simp only [schema_read, χ]; exact rd_entry0_delta_l ..)
    ε (Fin.cases βY (fun _ => f.property)) A.property
  have fiber x : M.mem x B₁ ↔ M.mem x A.val ∧ Rd_entry_d x β f.val :=
    (raw₁ x).trans (and_congr_right fun _ => edge x)
  have pullB : Pull_d D π B₁ B := by
    intro s
    constructor
    · intro hs
      have hsD := vBounds B hB s hs
      obtain_dep ⟨y, _, sy⟩ := ((dSpace s).mp hsD).2.1 z hz₁
      obtain ⟨hsA, yβ⟩ := (spec s y hsD sy).mp hs
      exact ⟨hsD, y, (fiber y).mpr ⟨(pullAt hsD sy).mp hsA, yβ⟩,
        (coord.2 s y).mpr ⟨hsD, sy⟩⟩
    · rintro ⟨hsD, y, hy, sy⟩
      have zy := ((coord.2 s y).mp sy).2
      obtain ⟨hyA, yβ⟩ := (fiber y).mp hy
      exact (spec s y hsD zy).mpr ⟨(pullAt hsD zy).mpr hyA, yβ⟩
  have hB₁W := (push.member_l Z.1 (fun x hx => aBound x ((fiber x).mp hx).1) pullB).mpr hB
  exact ⟨β', ⟨B₁, hB₁⟩, hβ, hB₁W, fun x =>
    (fiber x.val).trans (and_congr_right fun _ => (rt_entry_l tr nx Z.1 x β' f).symm)⟩

/-- The pushforward of the actual critical singleton has exact measure-one
fibers for every regressive function in the target model. -/
theoremₛ js_order_zero_target_projected_normal_from_archive_l
    {ω μ k K X E₀ A₀ Y S E₁ B₀ j row ν F ℓ W : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (archiveEdge : Rd_entry_d A₀ B₀ j)
    (geometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀)
    (rowMem : M.mem row B₀) (tag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F)
    (hμ : M.mem μ Y) (hW : M.mem W Y) (push : Ed_push_d data.D μ data.V data.π W) :
    Nm_normal_d (M := rt_model_l Y ⟨⟨μ, hμ⟩⟩) ⟨μ, hμ⟩ ⟨W, hW⟩ := by
  let z := data.zero
  let n := data.one
  have hn : M.mem n ω := data.one_mem
  have hz : M.mem z ω := (hω.isOrdinal (ZF.modelsKP Z)).transitive n hn z data.zero_mem
  have one i : M.mem i n ↔ i = z := ⟨data.singleton i, fun eq => eq.symm ▸ data.zero_mem⟩
  have distinct : z ≠ n := by
    intro eq
    have hzN : M.mem z n := data.zero_mem
    rw [eq] at hzN
    exact KP.mem_irrefl_d (ZF.modelsKP Z) n hzN
  obtain_dep ⟨m, succ, hm⟩ := hω.1.2 n hn
  have two i : M.mem i m ↔ i = z ∨ i = n :=
    (succ i).trans (or_congr (one i) ⟨Z.1.eq_of_same_members i n, fun eq => by
      subst i
      exact fun _ => Iff.rfl⟩)
  obtain_dep ⟨a, V, b, T, D, E, aV, ac, bT, bc, hDV, hET, dv, et, tests⟩ :=
    js_tn_column_read_l.mp (js_tn_image_column_l Z hω hz hn hm data.zero_mem succ trX
      target.transitive emb crit archiveEdge geometry rowMem tag)
  have hμℓ := (data.support.bound_l data.support_zero).2
  have sameSupport := (js_tn_constant_fn_l Z hμℓ ac).ext_l Z.1 data.support (fun i hi =>
    ⟨μ, ac.2 i hi, ((one i).mp hi).symm ▸ data.support_zero⟩)
  have sameValue := family.function data.a V data.V (sameSupport ▸ aV) data.measure
  subst V
  have unary := family.at_l Z.1 data.measure data.support data.space
  have sameD : D = data.D := Z.1.eq_of_same_members D data.D fun s =>
    ⟨unary.base.bounds D hDV s, dv data.D unary.base.top s⟩
  subst D
  have bf := js_tn_constant_fn_l Z hμℓ bc
  obtain_dep ⟨m₀, E', _, bf', eSpace, binary⟩ := family.measure b T bT
  have sameArity := bf'.domain_eq_l Z.1 bf
  subst m₀
  have sameE : E' = E := Z.1.eq_of_same_members E' E fun s =>
    ⟨et E' binary.base.top s, binary.base.bounds E hET s⟩
  subst E'
  have hFY : M.mem F Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    have hB₀ := map.1.1.output_mem_of_pairMember archiveEdge
    exact (rd_triple_mem_l tag target.transitive (target.transitive B₀ hB₀ row rowMem)).2.2
  have hTY := (rd_entry_transitive_l target.transitive hFY bT).2
  have hEY := target.transitive T hTY E hET
  have coord : Ep_coord_d μ data.D z data.π :=
    ⟨fn0_of_function_l (ZF.modelsKP Z) data.projection, data.projection_read⟩
  exact js_tn_actual_normal_l Z target data.zero_mem two distinct hμ
    (target.transitive ω target.omega_mem z hz) (target.transitive ω target.omega_mem n hn)
    hEY hW data.space eSpace dv binary coord push tests

/-- The retained row yields a normal measure with the same selection edge
and projection as the complete measure of the previous construction. -/
theoremₛ js_order_zero_native_total_row_projected_normal_l
    {ω Ω μ K K' X R U Y S E₀ E₁ A j k β α row ν F ℓ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (hU : M.mem U X)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (oβ : M.IsOrdinal β) (sourceLevel : Ja_value_d E₀ β X)
    (cut : Je_seq_passive_cut_d E₁ Ω A) (oα : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (sourceGeometry : Js_order_zero_premouse_archive_geometry_d Z ω E₀)
    (rowMem : M.mem row A) (tag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F) :
    ∃ graph imageGraph Q, ∃ data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F,
      ∃ W, ∃ hμ : M.mem μ Y, ∃ hW : M.mem W Y,
        Rd_entry_d graph imageGraph j ∧ Rd_entry_d μ data.V imageGraph ∧
        M.mem Q Y ∧ Source_d Y μ Q ∧ Ed_push_d data.D μ data.V data.π W ∧
        Nm_measure_d (M := rt_model_l Y ⟨⟨μ, hμ⟩⟩) ⟨μ, hμ⟩ ⟨W, hW⟩ := by
  obtain_dep ⟨graph, imageGraph, Q, data, W, hμ, hW, image, value, hQ, power, push, maximal, free, complete⟩ :=
    js_order_zero_native_total_row_projected_complete_l Z owner cert collapse realizer emb hU
      target crit oβ sourceLevel cut oα level sourceGeometry rowMem tag family
  obtain_dep ⟨_, A₀, B₀, _, _, _, _, trace, archiveEdge, rowB₀, _⟩ :=
    js_order_zero_total_candidate_source_graph_l Z owner cert collapse realizer emb hU
      oβ sourceLevel cut oα level sourceGeometry rowMem tag family
  have geometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀ := by
    intro r v κ G hr tagged
    exact sourceGeometry r v κ G ((trace.1 r hr).2) tagged
  have normal := js_order_zero_target_projected_normal_from_archive_l Z owner.omega owner.transitive
    target emb crit archiveEdge geometry rowB₀ tag family data hμ hW push
  exact ⟨graph, imageGraph, Q, data, W, hμ, hW, image, value, hQ, power, push,
    ⟨maximal, free, complete, normal⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
