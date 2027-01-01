import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeTotalRowLocality
import YesMetaZFC.SetTheory.InnerModel.Separation.Bounded


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF InnerModel Stacking ZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_tm_constant_d / js_tm_constant_m (n x a) in M :=
  ⟪(∀ q ∈ a, ∃ i ∈ n, kpair0_sat_l(q, i, x)) ∧
    (∀ i ∈ n, rd_entry0_sat_l(i, x, a))⟫

private theorem js_tm_constant_delta_l {d} (n x a : Term d) :
    (js_tm_constant_m n x a).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (kpair0_delta_l ..))) (.forallMem _ (rd_entry0_delta_l ..))

private set_predicate Js_tm_top_d / js_tm_top_m (D V) in M :=
  ⟪∀ B ∈ V, B ⊆ D⟫

private theorem js_tm_top_delta_l {d} (D V : Term d) :
    (js_tm_top_m D V).IsDelta0 :=
  .forallMem _ (.atom ..)

section
variable (p : Bool)

/-- The first coordinate is the index and the second is the value of the
singleton coordinate. Both signs are evaluated on the same space E. -/
private set_predicate Js_tm_incidence_d / js_tm_incidence_m[p] (z n κ E C i s) in M :=
  ⟪∃ t ∈ E, rd_entry0_sat_l(z, i, t) ∧
    (∃ x ∈ κ, rd_entry0_sat_l(z, x, s) ∧ rd_entry0_sat_l(n, x, t)) ∧
    (if p then t ∈ C else ¬ t ∈ C)⟫

private theorem js_tm_incidence_delta_l {d} (z n κ E C i s : Term d) :
    (js_tm_incidence_m p z n κ E C i s).IsDelta0 := by
  cases p
  · exact .existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) (.neg (.mem ..))))
  · exact .existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) (.mem ..)))

private set_predicate Js_tm_section_d / js_tm_section_m[p] (z n κ D E C i B) in M :=
  ⟪∀ s ∈ D, s ∈ B ↔ Js_tm_incidence_d[p] (z, n, κ, E, C, i, s)⟫

private theorem js_tm_section_delta_l {d} (z n κ D E C i B : Term d) :
    (js_tm_section_m p z n κ D E C i B).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (js_tm_incidence_delta_l p ..))

private set_predicate Js_tm_intersection_d / js_tm_intersection_m[p] (z n κ D E V C) in M :=
  ⟪∀ δ ∈ κ, (∀ i ∈ δ, ∃ B ∈ V, Js_tm_section_d[p] (z, n, κ, D, E, C, i, B)) →
    ∃ H ∈ V, ∀ s ∈ D, s ∈ H ↔ ∀ i ∈ δ, Js_tm_incidence_d[p] (z, n, κ, E, C, i, s)⟫

private theorem js_tm_intersection_delta_l {d} (z n κ D E V C : Term d) :
    (js_tm_intersection_m p z n κ D E V C).IsDelta0 :=
  .forallMem _ (.imp (.forallMem _ (.existsMem _ (js_tm_section_delta_l p ..)))
    (.existsMem _ (.forallMem _ (.iff (.mem ..) (.forallMem _ (js_tm_incidence_delta_l p ..))))))

end

private set_predicate Js_tm_column_d / js_tm_column_m (z n m κ F) in M :=
  ⟪∃ p ∈ F, ∃ u ∈ p, ∃ a ∈ u, ∃ v ∈ p, ∃ V ∈ v,
    kpair0_sat_l(p, a, V) ∧ Js_tm_constant_d(n, κ, a) ∧
    (∃ q ∈ F, ∃ w ∈ q, ∃ b ∈ w, ∃ t ∈ q, ∃ T ∈ t,
      kpair0_sat_l(q, b, T) ∧ Js_tm_constant_d(m, κ, b) ∧
      (∃ D ∈ V, ∃ E ∈ T, Js_tm_top_d(D, V) ∧ Js_tm_top_d(E, T) ∧
        (∀ C ∈ T, Js_tm_intersection_d[true] (z, n, κ, D, E, V, C) ∧
          Js_tm_intersection_d[false] (z, n, κ, D, E, V, C))))⟫

private theorem js_tm_column_delta_l {d} (z n m κ F : Term d) :
    (js_tm_column_m z n m κ F).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  refine .conj (kpair0_delta_l ..) (.conj (js_tm_constant_delta_l ..) ?_)
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
  refine .conj (kpair0_delta_l ..) (.conj (js_tm_constant_delta_l ..) ?_)
  exact .existsMem _ (.existsMem _ (.conj (js_tm_top_delta_l ..) (.conj (js_tm_top_delta_l ..)
    (.forallMem _ (.conj (js_tm_intersection_delta_l true ..) (js_tm_intersection_delta_l false ..))))))

private theoremₛ js_tm_column_read_l {z n m κ F : M.Domain} :
    Js_tm_column_d z n m κ F ↔ ∃ a V b T D E,
      Rd_entry_d a V F ∧ Js_tm_constant_d n κ a ∧
      Rd_entry_d b T F ∧ Js_tm_constant_d m κ b ∧
      M.mem D V ∧ M.mem E T ∧ Js_tm_top_d D V ∧ Js_tm_top_d E T ∧
      ∀ C, M.mem C T → Js_tm_intersection_d true z n κ D E V C ∧
        Js_tm_intersection_d false z n κ D E V C := by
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

private set_predicate Js_tm_archive_d / js_tm_archive_m (z n m A) in M :=
  ⟪∀ r ∈ A, ∀ s ∈ r, ∀ ν ∈ s, ∀ t ∈ r, ∀ q ∈ t,
    ∀ u ∈ q, ∀ κ ∈ u, ∀ v ∈ q, ∀ F ∈ v,
    kpair0_sat_l(r, ν, q) → kpair0_sat_l(q, κ, F) → Js_tm_column_d(z, n, m, κ, F)⟫

private theorem js_tm_archive_delta_l {d} (z n m A : Term d) :
    (js_tm_archive_m z n m A).IsDelta0 := by
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_))))
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ ?_)))
  exact .imp (kpair0_delta_l ..) (.imp (kpair0_delta_l ..) (js_tm_column_delta_l ..))

private theoremₛ js_tm_archive_read_l {z n m A : M.Domain} :
    Js_tm_archive_d z n m A ↔
      ∀ r ν κ F, M.mem r A → Rd_triple_d r ν κ F → Js_tm_column_d z n m κ F := by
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
private theoremₛ js_tm_enclose_sets_l {P B S : M.Domain}
    (closed : Rd_closed_d P) (hB : M.mem B P) (trB : M.TransitiveSet B)
    (hS : M.mem S P) (bounded : ∀ a, M.mem a S → M.MemberSubset a B) :
    ∃ T, M.mem T P ∧ M.TransitiveSet T ∧ M.MemberSubset B T ∧ M.MemberSubset S T := by
  obtain_dep ⟨T, hTP, spec⟩ := closed.union_l (ZF.modelsKP Z) hB hS
  refine ⟨T, hTP, ?_, fun x hx => (spec x).mpr (Or.inl hx), fun x hx => (spec x).mpr (Or.inr hx)⟩
  intro x hx y hy
  exact (spec y).mpr (Or.inl (((spec x).mp hx).elim
    (fun hx => trB x hx y hy) (fun hx => bounded x hx y hy)))

include Z in
/-- Decode a component-owned incidence code into a graph by separating
the product of its actual index set and the unary component. -/
private theoremₛ js_tm_decode_sequence_l
    {P z n m κ δ D E V C : M.Domain} (p : Bool)
    (closed : Rd_closed_d P) (tr : M.TransitiveSet P)
    (hκ : M.mem κ P) (oκ : M.IsOrdinal κ) (hz : M.mem z κ) (hn : M.mem n κ)
    (small : M.MemberSubset m κ) (single : M.MemberSubset n κ) (hδ : M.mem δ κ)
    (hD : M.mem D P) (hE : M.mem E P) (hV : M.mem V P) (hC : M.mem C P)
    (dSpace : Ep_space_d κ n D) (eSpace : Ep_space_d κ m E)
    (bounds : Js_tm_top_d D V) (subC : M.MemberSubset C E)
    (total : ∀ i, M.mem i δ → ∃ B, M.mem B V ∧ Js_tm_section_d p z n κ D E C i B) :
    ∃ g, M.mem g P ∧ Fn0_d δ V g ∧
      ∀ i B, Rd_entry_d i B g ↔
        M.mem i δ ∧ M.mem B V ∧ Js_tm_section_d p z n κ D E C i B := by
  obtain_dep ⟨B, hBP, trB, κB, pairs⟩ := rd_kpair_bound_l (ZF.modelsKP Z) closed hκ oκ.transitive
  have boundFn {l s : M.Domain} (low : M.MemberSubset l κ) (fn : Fn0_d l κ s) :
      M.MemberSubset s B := by
    intro q hq
    obtain_dep ⟨i, hi, x, hx, pair⟩ := fn.1 q hq
    exact pairs i x q (low i hi) hx pair
  obtain_dep ⟨J, hJP, specJ⟩ := closed.union_l (ZF.modelsKP Z) hD hE
  obtain_dep ⟨T, hTP, trT, BT, JT⟩ := js_tm_enclose_sets_l Z closed hBP trB hJP (fun a ha =>
    ((specJ a).mp ha).elim (fun h => boundFn single ((dSpace a).mp h))
      (fun h => boundFn small ((eSpace a).mp h)))
  have DT : M.MemberSubset D T := fun s hs => JT s ((specJ s).mpr (Or.inl hs))
  have ET : M.MemberSubset E T := fun s hs => JT s ((specJ s).mpr (Or.inr hs))
  obtain_dep ⟨H, hHP, trH, TH, VH⟩ := js_tm_enclose_sets_l Z closed hTP trT hV
    (fun A hA s hs => DT s (bounds A hA s hs))
  have κH : M.MemberSubset κ H := fun x hx => TH x (BT x (κB x hx))
  obtain_dep ⟨K, hKP, trK, HK, all⟩ := rd_finite_bounded_l (ZF.modelsKP Z) closed hHP trH [D, E, C, V, κ] (by
    intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hD, fun s hs => TH s (DT s hs)⟩
    · exact ⟨hE, fun s hs => TH s (ET s hs)⟩
    · exact ⟨hC, fun s hs => TH s (ET s (subC s hs))⟩
    · exact ⟨hV, VH⟩
    · exact ⟨hκ, κH⟩)
  have κK : M.MemberSubset κ K := fun x hx => HK x (κH x hx)
  have δP := tr κ hκ δ hδ
  obtain_dep ⟨Q, hQP, product⟩ := closed.exists_l (ZF.modelsKP Z) .prod δP hV δP
  obtain_dep ⟨L, hLP, trL, KL, pair⟩ := rd_kpair_bound_l (ZF.modelsKP Z) closed hKP trK
  obtain_dep ⟨U, hUP, trU, LU, hQU⟩ := rd_bounded_enclosed_l (ZF.modelsKP Z) closed hLP trL hQP (by
    intro q hq
    obtain_dep ⟨i, A, hi, hA, tag⟩ := (product q).mp hq
    exact pair i A q (κK i (oκ.transitive δ hδ i hi)) (HK A (VH A hA)) tag)
  let ρ : Env M 8 :=
    ⟨Fin.cases δ (Fin.cases V (Fin.cases z (Fin.cases n (Fin.cases κ
      (Fin.cases D (Fin.cases E (fun _ => C))))))), fun _ => κ⟩
  let matrix : Formula 1 9 :=
    Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (js_tm_section_m p (.bound 5) (.bound 6) (.bound 7) (.bound 8)
          (.bound 9) (.bound 10) (.bound 1) .newest)))
  have closedMatrix : matrix.FreeClosed := by
    simp -implicitDefEqProofs [matrix, Definitional.Formula.FreeClosed]
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ[closedMatrix] matrix
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (js_tm_section_delta_l p ..))) }
  have land {x : M.Domain} (h : M.mem x K) : M.mem x U := LU x (KL x h)
  have sat q : φ.toUnarySchema.denote ρ q ↔
      ∃ i, M.mem i δ ∧ ∃ A, M.mem A V ∧ KPair_d M q i A ∧ Js_tm_section_d p z n κ D E C i A := by
    simp only [φ, matrix, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1, js_tm_section_sat_l p Z.1] <;> rfl
  have params : ∀ i, M.mem (ρ.bound i) U :=
    Fin.cases (land (κK δ hδ)) (Fin.cases (land (all V (by simp)))
      (Fin.cases (land (κK z hz)) (Fin.cases (land (κK n hn)) (Fin.cases (land (all κ (by simp)))
        (Fin.cases (land (all D (by simp))) (Fin.cases (land (all E (by simp)))
          (fun _ => land (all C (by simp)))))))))
  obtain_dep ⟨g, hg, read⟩ := rd_separation_l (ZF.modelsKP Z) closed tr hUP trU φ ρ params hQU
  have edges i A : Rd_entry_d i A g ↔ M.mem i δ ∧ M.mem A V ∧ Js_tm_section_d p z n κ D E C i A := by
    constructor
    · rintro ⟨q, tag, hq⟩
      obtain_dep ⟨j, hj, B, hB, tag', rowRead⟩ := (sat q).mp ((read q).mp hq).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      exact ⟨hj, hB, rowRead⟩
    · rintro ⟨hi, hA, rowRead⟩
      obtain ⟨q, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total i A
      exact ⟨q, tag, (read q).mpr ⟨(product q).mpr ⟨i, A, hi, hA, tag⟩,
        (sat q).mpr ⟨i, hi, A, hA, tag, rowRead⟩⟩⟩
  have unique i A B (a : Rd_entry_d i A g) (b : Rd_entry_d i B g) : A = B := by
    obtain ⟨_, hA, sa⟩ := (edges i A).mp a
    obtain ⟨_, hB, sb⟩ := (edges i B).mp b
    exact Z.1.eq_of_same_members A B (fun s =>
      ⟨fun hs => (sb s (bounds A hA s hs)).mpr ((sa s (bounds A hA s hs)).mp hs),
        fun hs => (sa s (bounds B hB s hs)).mpr ((sb s (bounds B hB s hs)).mp hs)⟩)
  have values i (hi : M.mem i δ) : ∃ A, M.mem A V ∧ Rd_entry_d i A g := by
    obtain_dep ⟨A, hA, rowRead⟩ := total i hi
    exact ⟨A, hA, (edges i A).mpr ⟨hi, hA, rowRead⟩⟩
  have rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) g := fun q hq => by
    obtain_dep ⟨i, A, _, _, tag⟩ := (product q).mp ((read q).mp hq).1
    exact ⟨i, A, tag⟩
  refine ⟨g, hg, fn0_of_function_l (ZF.modelsKP Z) ⟨⟨rel, unique⟩, ?_, values⟩, edges⟩
  exact fun i => ⟨fun hi => (values i hi).imp (fun _ => And.right),
    fun ⟨A, hA⟩ => ((edges i A).mp hA).1⟩

private theoremₛ js_tm_local_column_l
    {ω z n m κ P R d L G F : M.Domain} (hω : M.IsOmega ω)
    (hz : M.mem z ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (tr : M.TransitiveSet P) (closed : Rd_closed_d P) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P R)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L G)
    (included : ∀ a V, Rd_entry_d a V G → Rd_entry_d a V F) :
    Js_tm_column_d z n m κ F := by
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
  have ωκ : M.mem ω κ := short.uncountable
  have κL : M.mem κ L := short.above
  have low r (hr : M.mem r ω) : M.mem r κ := oκ.transitive ω ωκ r hr
  have sub r (hr : M.mem r ω) : M.MemberSubset r κ := fun x hx =>
    oκ.transitive r (low r hr) x hx
  have component (r : M.Domain) (hr : M.mem r ω) :
      ∃ a V D : N.Domain, Fn0_d (⟨r, tr ω hωP r hr⟩ : N.Domain) l a ∧
        Rd_entry_d a V g ∧ Js_tm_constant_d r κ a.val ∧
        (∀ s : N.Domain, N.mem s D ↔ Fn0_d (⟨r, tr ω hωP r hr⟩ : N.Domain) k s) ∧
        Ep_space_d κ r D.val ∧ N.mem D V ∧ Js_tm_top_d D.val V.val := by
    obtainₛ a, fn, read := ⟪r ↦ κ⟫ using (kp_pair_l (ZF.modelsKP Z)) via κL
    have af : Fn0_d r L a := fn0_of_function_l (ZF.modelsKP Z) fn
    have constant : Js_tm_constant_d r κ a := by
      refine ⟨?_, fun i hi => (read i κ).mpr ⟨hi, rfl⟩⟩
      intro q hq
      obtain_dep ⟨i, hi, y, _, tag⟩ := af.1 q hq
      exact ⟨i, hi, ((read i y).mp ⟨q, tag, hq⟩).2 ▸ tag⟩
    have haP := sc_finite_function_l (ZF.modelsKP Z) hω tr pair union hωP (tr L hLP) hr af
    let a' : N.Domain := ⟨a, haP⟩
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
      · let s' : N.Domain := ⟨s,
          sc_finite_function_l (ZF.modelsKP Z) hω tr pair union hωP (tr κ hκP) hr fs⟩
        exact (space s').mpr ((rt_fn_l tr nx Z.1 r' k s').mpr fs)
    refine ⟨a', V, D, fit, edge, constant, space, ambient, maximal.1.2.1, ?_⟩
    intro B hB x hx
    let B' : N.Domain := ⟨B, tr V.val V.property B hB⟩
    exact maximal.1.1 B' hB ⟨x, tr B B'.property x hx⟩ hx
  obtain_dep ⟨a, V, D, fit, edge, ac, space, dSpace, hDV, dv⟩ := component n hn
  obtain_dep ⟨b, T, E, _, edge₂, bc, _, eSpace, hET, et⟩ := component m hm
  let n' : N.Domain := ⟨n, tr ω hωP n hn⟩
  have complete p C (hC : M.mem C T.val) :
      Js_tm_intersection_d p z n κ D.val E.val V.val C := by
    intro δ hδ total
    obtain_dep ⟨f, hfP, hf, read⟩ :=
      js_tm_decode_sequence_l Z p closed tr hκP oκ (low z hz) (low n hn)
        (sub m hm) (sub n hn) hδ D.property E.property V.property
        (tr T.val T.property C hC) dSpace eSpace dv (fun t ht => et C hC t ht) total
    let δ' : N.Domain := ⟨δ, tr κ hκP δ hδ⟩
    let f' : N.Domain := ⟨f, hfP⟩
    obtain_dep ⟨H, hH, inter⟩ := short.complete n' a V D fit edge space δ' hδ f'
      ((rt_fn_l tr nx Z.1 δ' V f').mpr hf)
    refine ⟨H.val, hH, fun s hs => ⟨?_, ?_⟩⟩
    · intro hsH i hi
      let s' : N.Domain := ⟨s, tr D.val D.property s hs⟩
      let i' : N.Domain := ⟨i, tr δ δ'.property i hi⟩
      obtain_dep ⟨B, hB, iB⟩ := hf.2.1 i hi
      let B' : N.Domain := ⟨B, tr V.val V.property B hB⟩
      have both := ((inter s').mp hsH).2 i' hi B' hB ((rt_entry_l tr nx Z.1 i' B' f').mpr iB)
      exact (((read i B).mp iB).2.2 s hs).mp both
    · intro all
      let s' : N.Domain := ⟨s, tr D.val D.property s hs⟩
      apply (inter s').mpr
      refine ⟨hs, fun i hi B hB iB => ?_⟩
      have amb := (rt_entry_l tr nx Z.1 i B f').mp iB
      exact (((read i.val B.val).mp amb).2.2 s hs).mpr (all i.val hi)
  exact js_tm_column_read_l.mpr ⟨a.val, V.val, b.val, T.val, D.val, E.val,
    included a.val V.val ((rt_entry_l tr nx Z.1 a V g).mp edge), ac,
    included b.val T.val ((rt_entry_l tr nx Z.1 b T g).mp edge₂), bc, hDV, hET, dv, et,
    fun C hC => ⟨complete true C hC, complete false C hC⟩⟩

private theoremₛ js_tm_image_column_l
    {ω z n m μ k X E₀ A₀ Y E₁ B₀ j row ν F : M.Domain}
    (hω : M.IsOmega ω) (hz : M.mem z ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (archiveEdge : Rd_entry_d A₀ B₀ j)
    (geometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀)
    (rowMem : M.mem row B₀) (tag : Rd_triple_d row ν μ F) :
    Js_tm_column_d z n m μ F := by
  have old : Js_tm_archive_d z n m A₀ := by
    apply js_tm_archive_read_l.mpr
    intro r v κ G hr tagged
    obtain_dep ⟨P, R, d, L, G₀, tr, closed, model, loc, included⟩ := geometry r v κ G hr tagged
    exact js_tm_local_column_l Z hω hz hn hm tr closed model loc included
  have ωμ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hω emb trX trY crit
  have fixed a (ha : M.mem a ω) := crit.fixed a (crit.ordinal.transitive ω ωμ a ha)
  let env (A : M.Domain) : Env M 4 :=
    ⟨Fin.cases A (Fin.cases z (Fin.cases n (fun _ => m))), fun _ => A⟩
  let φ : Formula 1 4 := js_tm_archive_m (.bound 1) (.bound 2) (.bound 3) .newest
  have sat (A : M.Domain) : Formula.satisfies (env A) φ ↔ Js_tm_archive_d z n m A :=
    js_tm_archive_sat_l Z.1 (env A) (.bound 1) (.bound 2) (.bound 3) .newest
  have closed : φ.FreeClosed := js_tm_archive_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have transfer := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω emb trX trY φ closed (js_tm_archive_delta_l ..)
    (env A₀) (env B₀) (Fin.cases archiveEdge (Fin.cases (fixed z hz) (Fin.cases (fixed n hn) (fun _ => fixed m hm))))
  exact js_tm_archive_read_l.mp ((sat B₀).mp (transfer.mp ((sat A₀).mpr old))) row ν μ F rowMem tag

include Z in
private theoremₛ js_tm_constant_fn_l {r x a L : M.Domain} (hx : M.mem x L)
    (constant : Js_tm_constant_d r x a) : Fn0_d r L a := by
  obtainₛ b, fn, read := ⟪r ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
  have bf := fn0_of_function_l (ZF.modelsKP Z) fn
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
private theoremₛ js_tm_two_point_l {z n m κ i x : M.Domain}
    (two : ∀ j, M.mem j m ↔ j = z ∨ j = n) (distinct : z ≠ n)
    (hi : M.mem i κ) (hx : M.mem x κ) :
    ∃ t, Fn0_d m κ t ∧ Rd_entry_d z i t ∧ Rd_entry_d n x t := by
  obtainₛ t, ht, read := ⟪j ∈ m ↦ y ∈ κ | (j = z ∧ y = i) ∨ (j = n ∧ y = x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro j hj
    rcases (two j).mp hj with rfl | rfl
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨x, Or.inr ⟨rfl, rfl⟩⟩
  case unique =>
    intro j _ v w hv hw
    rcases hv with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;> rcases hw with ⟨hw, rfl⟩ | ⟨hw, rfl⟩
    · rfl
    · exact (distinct (hv.symm.trans hw)).elim
    · exact (distinct (hw.symm.trans hv)).elim
    · rfl
  case bound => exact fun _ _ _ h => h.elim (fun h => h.2.symm ▸ hi) (fun h => h.2.symm ▸ hx)
  exact ⟨t, fn0_of_function_l (ZF.modelsKP Z) ht,
    (read z i).mpr ⟨(two z).mpr (.inl rfl), .inl ⟨rfl, rfl⟩⟩,
    (read n x).mpr ⟨(two n).mpr (.inr rfl), .inr ⟨rfl, rfl⟩⟩⟩

private set_predicate Js_tm_code_d / js_tm_code_m (δ V f z n κ t) in M :=
  ⟪∃ i ∈ δ, ∃ B ∈ V, rd_entry0_sat_l(i, B, f) ∧ rd_entry0_sat_l(z, i, t) ∧
    (∃ s ∈ B, ∃ x ∈ κ, rd_entry0_sat_l(z, x, s) ∧ rd_entry0_sat_l(n, x, t))⟫

private theorem js_tm_code_delta_l {d} (δ V f z n κ t : Term d) :
    (js_tm_code_m δ V f z n κ t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))

/-- The component decides the incidence code of the actual target graph.
The bounded intersection test is applied to the decision on that code. -/
private theoremₛ js_tm_complete_actual_sequence_l
    {ω K Y S z n m κ D E V T : M.Domain} (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (oκ : M.IsOrdinal κ) (one : ∀ j, M.mem j n ↔ j = z)
    (two : ∀ j, M.mem j m ↔ j = z ∨ j = n) (distinct : z ≠ n)
    (hκ : M.mem κ Y) (hz : M.mem z Y) (hn : M.mem n Y)
    (hD : M.mem D Y) (hE : M.mem E Y) (hV : M.mem V Y)
    (dSpace : Ep_space_d κ n D) (eSpace : Ep_space_d κ m E)
    (vBounds : Js_tm_top_d D V) (ultra : Sf_ultra_d Y E T)
    (tests : ∀ C, M.mem C T → Js_tm_intersection_d true z n κ D E V C ∧
      Js_tm_intersection_d false z n κ D E V C) :
    Ed_complete_d (M := rt_model_l Y ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨D, hD⟩ ⟨V, hV⟩ := by
  let nx : Nonempty {x // M.mem x Y} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l Y nx
  let tr := target.transitive
  let v : N.Domain := ⟨V, hV⟩
  obtain_dep ⟨_, model⟩ := target.code
  intro δ hδ f hf
  have fn := (rt_fn_l tr nx Z.1 δ v f).mp hf
  let ρ : Env M 6 :=
    ⟨Fin.cases δ.val (Fin.cases V (Fin.cases f.val (Fin.cases z (Fin.cases n (fun _ => κ))))),
      fun _ => κ⟩
  let matrix : Formula 1 7 :=
    js_tm_code_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest
  have closedMatrix : matrix.FreeClosed :=
    js_tm_code_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  let φ : UnarySchema 6 := { code := closedₛ[closedMatrix] matrix }
  have sat t : φ.denote ρ t ↔ Js_tm_code_d δ.val V f.val z n κ t := readₛ js_tm_code_sat_l Z.1 ..
  obtain_dep ⟨C, hCY, raw⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega tr model target.theory φ
    (by simp only [schema_read, φ, matrix]; exact js_tm_code_delta_l ..)
    ρ (Fin.cases δ.property (Fin.cases hV (Fin.cases f.property (Fin.cases hz (Fin.cases hn (fun _ => hκ)))))) hE
  have read t : M.mem t C ↔ M.mem t E ∧ Js_tm_code_d δ.val V f.val z n κ t :=
    (raw t).trans (and_congr_right fun _ => sat t)
  have subC : M.MemberSubset C E := fun t ht => ((read t).mp ht).1
  have codeValue {i B s t x : M.Domain} (is : Rd_entry_d i B f.val)
      (hs : M.mem s D) (sx : Rd_entry_d z x s) (ht : M.mem t E)
      (ti : Rd_entry_d z i t) (tx : Rd_entry_d n x t) :
      M.mem t C ↔ M.mem s B := by
    constructor
    · intro h
      obtain_dep ⟨_, j, _, A, _, ja, tj, s₀, hs₀, y, _, sy, ty⟩ := (read t).mp h
      have ft := fn0_function_l (ZF.modelsKP Z) ((eSpace t).mp ht)
      have ji := ft.1.2 z j i tj ti
      subst j
      have eqA := (fn0_function_l (ZF.modelsKP Z) fn).1.2 i A B ja is
      subst A
      have hB : M.mem B V := (fn.bound_l is).2
      have fs₀ := (dSpace s₀).mp (vBounds B hB s₀ hs₀)
      have fs := (dSpace s).mp hs
      have yx := ft.1.2 n y x ty tx
      subst y
      have same : s₀ = s := fs₀.ext_l Z.1 fs fun j hj =>
        ⟨x, ((one j).mp hj).symm ▸ sy, ((one j).mp hj).symm ▸ sx⟩
      exact same ▸ hs₀
    · intro hsB
      exact (read t).mpr ⟨ht, i, (fn.bound_l is).1, B, (fn.bound_l is).2, is, ti,
        s, hsB, x, (((dSpace s).mp hs).bound_l sx).2, sx, tx⟩
  have test (p : Bool) (A : M.Domain) (testA : Js_tm_intersection_d p z n κ D E V A)
      (sign : ∀ t, M.mem t E → ((if p then M.mem t A else ¬ M.mem t A) ↔ M.mem t C)) :
      ∃ H : N.Domain, N.mem H v ∧ ∀ s : N.Domain,
        N.mem s H ↔ M.mem s.val D ∧ Ed_all_d δ v f s := by
    have rowRead i B (edge : Rd_entry_d i B f.val) :
        Js_tm_section_d p z n κ D E A i B := by
      intro s hs
      constructor
      · intro hsB
        obtain_dep ⟨x, hx, sx⟩ := ((dSpace s).mp hs).2.1 z ((one z).mpr rfl)
        have hi : M.mem i κ := oκ.transitive δ.val hδ i (fn.bound_l edge).1
        obtain_dep ⟨t, ft, ti, tx⟩ := js_tm_two_point_l Z two distinct hi hx
        have ht := (eSpace t).mpr ft
        exact ⟨t, ht, ti, ⟨x, hx, sx, tx⟩, (sign t ht).mpr ((codeValue edge hs sx ht ti tx).mpr hsB)⟩
      · rintro ⟨t, ht, ti, ⟨x, _, sx, tx⟩, hsign⟩
        exact (codeValue edge hs sx ht ti tx).mp ((sign t ht).mp hsign)
    obtain_dep ⟨H, hH, inter⟩ := testA δ.val hδ (fun i hi => by
      obtain_dep ⟨B, hB, edge⟩ := fn.2.1 i hi
      exact ⟨B, hB, rowRead i B edge⟩)
    refine ⟨⟨H, tr V hV H hH⟩, hH, fun s => ⟨?_, ?_⟩⟩
    · intro hs
      have hsD := vBounds H hH s.val hs
      refine ⟨hsD, fun i hi B _ edge => ?_⟩
      have amb := (rt_entry_l tr nx Z.1 i B f).mp edge
      exact (rowRead i.val B.val amb s.val hsD).mpr ((inter s.val hsD).mp hs i.val hi)
    · rintro ⟨hsD, all⟩
      apply (inter s.val hsD).mpr
      intro i hi
      obtain_dep ⟨B, hB, edge⟩ := fn.2.1 i hi
      let i' : N.Domain := ⟨i, tr δ.val δ.property i hi⟩
      let B' : N.Domain := ⟨B, tr V hV B hB⟩
      exact (rowRead i B edge s.val hsD).mp (all i' hi B' hB ((rt_entry_l tr nx Z.1 i' B' f).mpr edge))
  let ψ : UnarySchema 1 := { code := closedₛ .neg (.mem .newest (.bound 1)) }
  let η : Env M 1 := ⟨fun _ => C, fun _ => E⟩
  have notC t : ψ.denote η t ↔ ¬ M.mem t C := by
    simp only [ψ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff] <;> rfl
  obtain_dep ⟨A, hAY, comp⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega tr model target.theory ψ
    (by simp only [schema_read, ψ]; exact .neg (.mem ..)) η (fun _ => hCY) hE
  have complement t : M.mem t A ↔ M.mem t E ∧ ¬ M.mem t C :=
    (comp t).trans (and_congr_right fun _ => notC t)
  rcases ultra.decides C A hCY subC hAY complement with hC | hA
  · exact test true C (tests C hC).1 (fun _ _ => Iff.rfl)
  · exact test false A (tests A hA).2 (fun t ht => ⟨fun no =>
      Classical.byContradiction (fun h => no ((complement t).mpr ⟨ht, h⟩)),
      fun yes h => ((complement t).mp h).2 yes⟩)

/-- The actual critical singleton in the retained column is complete for
every target sequence indexed below the critical point. -/
theoremₛ js_order_zero_target_singleton_complete_from_archive_l
    {ω μ k K X E₀ A₀ Y S E₁ B₀ j row ν F ℓ : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X E₀ Y E₁ j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (archiveEdge : Rd_entry_d A₀ B₀ j)
    (geometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀)
    (rowMem : M.mem row B₀) (tag : Rd_triple_d row ν μ F) (family : Em_source_d ω μ ℓ Y F)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ Y F)
    (hμ : M.mem μ Y) (hD : M.mem data.D Y) (hV : M.mem data.V Y) :
    Ed_complete_d (M := rt_model_l Y ⟨⟨μ, hμ⟩⟩) ⟨μ, hμ⟩ ⟨data.D, hD⟩ ⟨data.V, hV⟩ := by
  let z := data.zero
  let n := data.one
  have hn : M.mem n ω := data.one_mem
  have hz : M.mem z ω := (hω.isOrdinal (ZF.modelsKP Z)).transitive n hn z data.zero_mem
  have one j : M.mem j n ↔ j = z := ⟨data.singleton j, fun eq => eq.symm ▸ data.zero_mem⟩
  have distinct : z ≠ n := by
    intro eq
    have hzN : M.mem z n := data.zero_mem
    rw [eq] at hzN
    exact KP.mem_irrefl_d (ZF.modelsKP Z) n hzN
  obtain_dep ⟨m, succ, hm⟩ := hω.1.2 n hn
  have two j : M.mem j m ↔ j = z ∨ j = n :=
    (succ j).trans (or_congr (one j) ⟨Z.1.eq_of_same_members j n, fun eq => by
      subst j
      exact fun _ => Iff.rfl⟩)
  obtain_dep ⟨a, V, b, T, D, E, aV, ac, bT, bc, hDV, hET, dv, et, tests⟩ :=
    js_tm_column_read_l.mp (js_tm_image_column_l Z hω hz hn hm trX target.transitive
      emb crit archiveEdge geometry rowMem tag)
  have hμℓ := (data.support.bound_l data.support_zero).2
  have sameSupport := (js_tm_constant_fn_l Z hμℓ ac).ext_l Z.1 data.support (fun i hi =>
    ⟨μ, ac.2 i hi, ((one i).mp hi).symm ▸ data.support_zero⟩)
  have sameValue := family.function data.a V data.V (sameSupport ▸ aV) data.measure
  subst V
  have unary := family.at_l Z.1 data.measure data.support data.space
  have sameD : D = data.D := Z.1.eq_of_same_members D data.D fun s =>
    ⟨unary.base.bounds D hDV s, dv data.D unary.base.top s⟩
  subst D
  have bf := js_tm_constant_fn_l Z hμℓ bc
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
  exact js_tm_complete_actual_sequence_l Z target crit.ordinal one two distinct hμ
    (target.transitive ω target.omega_mem z hz) (target.transitive ω target.omega_mem n hn)
    hD hEY hV data.space eSpace dv binary tests

/-- Completeness of the projection obtained from the actual selected graph
in the retained total row. -/
theoremₛ js_order_zero_native_total_row_projected_complete_l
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
        Maximal_d (ℳ := rt_model_l Y ⟨⟨μ, hμ⟩⟩) ⟨μ, hμ⟩ ⟨W, hW⟩ ∧
        Ed_nonprincipal_d (M := rt_model_l Y ⟨⟨μ, hμ⟩⟩) ⟨W, hW⟩ ∧
        Ed_complete_d (M := rt_model_l Y ⟨⟨μ, hμ⟩⟩) ⟨μ, hμ⟩ ⟨μ, hμ⟩ ⟨W, hW⟩ := by
  obtain_dep ⟨graph, imageGraph, Q, data, W, hμ, hW, image, value, hQ, power, push, maximal, free⟩ :=
    js_order_zero_native_total_row_projected_nonprincipal_l Z owner cert collapse realizer emb hU
      target crit oβ sourceLevel cut oα level sourceGeometry rowMem tag family
  obtain_dep ⟨_, A₀, B₀, _, _, _, _, trace, archiveEdge, rowB₀, _⟩ :=
    js_order_zero_total_candidate_source_graph_l Z owner cert collapse realizer emb hU
      oβ sourceLevel cut oα level sourceGeometry rowMem tag family
  have geometry : Js_order_zero_premouse_archive_geometry_d Z ω A₀ := by
    intro r v κ G hr tagged
    exact sourceGeometry r v κ G ((trace.1 r hr).2) tagged
  obtain_dep ⟨_, code⟩ := target.code
  have ωμ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive target.transitive crit
  obtain_dep ⟨_, ownerμ⟩ := target.rebase_l hμ (crit.ordinal.transitive ω ωμ)
    (sc_ordinal_small_l Z target.omega target.transitive code target.theory hμ crit.ordinal)
  have hD := ownerμ.space_mem_l Z data.one_mem data.space
  have hπ := js_order_zero_singleton_projection_source_owned_l Z ownerμ data
  have hImage : M.mem imageGraph Y := by
    obtain_dep ⟨_, _, _, _, _, _, map⟩ := emb
    exact map.1.1.output_mem_of_pairMember image
  have hV := (rd_entry_transitive_l target.transitive hImage value).2
  have complete :=
    js_order_zero_target_singleton_complete_from_archive_l Z owner.omega owner.transitive
      target emb crit archiveEdge geometry rowB₀ tag family data hμ hD hV
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) data.π data.D μ := by
    refine ⟨⟨data.projection, data.projection_injective⟩, ?_⟩
    intro x hx
    obtainₛ s, hs, read := ⟪data.one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    have hsD := (data.space s).mpr (fn0_of_function_l (ZF.modelsKP Z) hs)
    exact ⟨s, hsD, (data.projection_read s x).mpr
      ⟨hsD, (read data.zero x).mpr ⟨data.zero_mem, rfl⟩⟩⟩
  exact ⟨graph, imageGraph, Q, data, W, hμ, hW, image, value, hQ, power, push, maximal, free,
    js_phalanx_project_complete_l Z target.omega target.transitive code target.theory
      hμ hD hπ bij hV hW push complete⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
