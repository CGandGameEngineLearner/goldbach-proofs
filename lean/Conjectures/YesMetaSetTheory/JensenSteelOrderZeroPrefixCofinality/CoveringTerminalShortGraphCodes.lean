import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch

/-! # 原有界代表函数的子集码

原根在 ν 内编号 K × ν，再把原函数逐值的成员关系分离成 ν 的子集。
相同定义域上的两个函数由同一个子集码确定。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_short_graph_bit_d / js_short_graph_bit_m (P K powerν number f i) in M :=
  ⟪∃ s ∈ K, ∃ v ∈ powerν, ∃ x ∈ v, ∃ p ∈ P,
    rd_entry0_sat_l(s, v, f) ∧ kpair0_sat_l(p, s, x) ∧ rd_entry0_sat_l(p, i, number)⟫

private theoremₛ js_short_graph_bit_delta_l {k} (P K powerν number f i : Term k) :
    (js_short_graph_bit_m P K powerν number f i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))))

private set_predicate Js_short_graph_code_d / js_short_graph_code_m (ν P K powerν number f U) in M :=
  ⟪∀ i ∈ ν, i ∈ U ↔ Js_short_graph_bit_d(P, K, powerν, number, f, i)⟫

private theoremₛ js_short_graph_code_delta_l {k} (ν P K powerν number f U : Term k) :
    (js_short_graph_code_m ν P K powerν number f U).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (js_short_graph_bit_delta_l ..))

private theoremₛ js_short_graph_bit_read_l
    {ν K powerν P number D f s v x p i : M.Domain}
    (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) number P ν) (fn : Fn0_d D powerν f)
    (hs : M.mem s K) (hv : M.mem v powerν) (hp : M.mem p P)
    (hsv : Rd_entry_d s v f) (pair : KPair_d M p s x) (hpi : Rd_entry_d p i number) :
    Js_short_graph_bit_d P K powerν number f i ↔ M.mem x v := by
  constructor
  · rintro ⟨t, _, w, _, y, hy, q, _, htw, pair', hqi⟩
    have eq := index.2 q p i hqi hpi
    subst q
    obtain ⟨es, ex⟩ := kpair_injective_l M pair' pair
    subst t y
    have ev := (fn0_function_l (ZF.modelsKP Z) fn).1.2 s w v htw hsv
    exact ev ▸ hy
  · intro hx
    exact ⟨s, hs, v, hv, x, hx, p, hp, hsv, pair, hpi⟩

private theoremₛ js_cover_short_graph_code_kernel_l
    {ω ν K X R P powerν number n D f g U : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (power : Source_d X ν powerν)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P K ν) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) number P ν)
    (hn : M.mem n ω) (space : Ep_space_d ν n D)
    (ff : Fn0_d D powerν f) (fg : Fn0_d D powerν g)
    (cf : Js_short_graph_code_d ν P K powerν number f U)
    (cg : Js_short_graph_code_d ν P K powerν number g U) : f = g := by
  apply ff.ext_l Z.1 fg
  intro s hs
  have hsK := (root.finite_l (ZF.modelsKP Z) s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)⟩
  obtain_dep ⟨v, hv, hsv⟩ := ff.2.1 s hs
  obtain_dep ⟨w, hw, hsw⟩ := fg.2.1 s hs
  have subV := ((power v).mp hv).2
  have subW := ((power w).mp hw).2
  have reads x (hx : M.mem x ν) : M.mem x v ↔ M.mem x w := by
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total s x
    have hp := (product p).mpr ⟨s, hsK, x, hx, pair⟩
    obtain_dep ⟨i, hi, entry⟩ := index.1.2.2 p hp
    have bitF := js_short_graph_bit_read_l Z index ff hsK hv hp hsv pair entry
    have bitG := js_short_graph_bit_read_l Z index fg hsK hw hp hsw pair entry
    exact bitF.symm.trans ((cf i hi).symm.trans ((cg i hi).trans bitG))
  have eq := Z.1.eq_of_same_members v w fun x =>
    ⟨fun hx => (reads x (subV x hx)).mp hx, fun hx => (reads x (subW x hx)).mpr hx⟩
  exact ⟨v, hsv, eq.symm ▸ hsw⟩

/-- The original root assigns incidence codes in its relative power set of ν.
    On functions with the same finite component domain, the code is injective. -/
theoremₛ js_cover_short_graph_codes_l
    {ω ν K X R powerν G : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν K X R) (oν : M.IsOrdinal ν)
    (hpowerX : M.mem powerν X) (power : Source_d X ν powerν) (hGX : M.mem G X) :
    ∃ codes, M.mem codes X ∧ Fn0_d G powerν codes ∧
      ∀ n D f g U, M.mem n ω → Ep_space_d ν n D → Fn0_d D powerν f → Fn0_d D powerν g →
        Rd_entry_d f U codes → Rd_entry_d g U codes → f = g := by
  obtain_dep ⟨_, model⟩ := root.code
  obtain_dep ⟨k, hkX, ki⟩ := root.finite_index_l Z oν
  obtain_dep ⟨idν, hidX, idFn, diagonal⟩ :=
    sc_identity_l Z root.omega root.transitive model root.theory root.cardinal_mem
  have vi : Sc_index_d ν ν idν := Sc_index_d.of_injection_l (ZF.modelsKP Z) oν
    ⟨fn0_function_l (ZF.modelsKP Z) idFn, fun x y z hx hy =>
      ((diagonal x z).mp hx).2.trans ((diagonal y z).mp hy).2.symm⟩
  have hKX := root.finite.mem_l
  obtain_dep ⟨P, hPX, product⟩ := (root.algebra_l (ZF.modelsKP Z)).product K ν hKX root.cardinal_mem
  obtain_dep ⟨number, hnumberX, index⟩ := ep_product_index_l Z root hKX root.cardinal_mem hPX
    product hkX hidX (Sc_index_d.of_injection_l (ZF.modelsKP Z) oν ki) vi
  have codeExists f (hf : M.mem f G) :
      ∃ U, M.mem U powerν ∧ Js_short_graph_code_d ν P K powerν number f U := by
    let ρ : Env M 5 := ⟨Fin.cases f (Fin.cases number (Fin.cases powerν (Fin.cases K (fun _ => P)))),
      fun _ => f⟩
    let φ : UnarySchema 5 := { code := closedₛ (js_short_graph_bit_m
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
    have sat i : φ.denote ρ i ↔ Js_short_graph_bit_d P K powerν number f i :=
      readₛ js_short_graph_bit_sat_l Z.1 ..
    obtain_dep ⟨U, hUX, reads⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega root.transitive model root.theory
      φ (by
        simp only [schema_read, φ]
        exact js_short_graph_bit_delta_l ..)
      ρ (Fin.cases (root.transitive G hGX f hf) (Fin.cases hnumberX
        (Fin.cases hpowerX (Fin.cases hKX (fun _ => hPX))))) root.cardinal_mem
    exact ⟨U, (power U).mpr ⟨hUX, fun i hi => ((reads i).mp hi).1⟩,
      fun i hi => (reads i).trans ((and_iff_right hi).trans (sat i))⟩
  let ρ : Env M 5 := ⟨Fin.cases number (Fin.cases powerν (Fin.cases K (Fin.cases P (fun _ => ν)))),
    fun _ => ν⟩
  let φ : BinarySchema 5 := { code := closedₛ (js_short_graph_code_m
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat f U : φ.denote ρ f U ↔ Js_short_graph_code_d ν P K powerν number f U :=
    readₛ js_short_graph_code_sat_l Z.1 ..
  obtain_dep ⟨codes, hcodesX, fn, selected⟩ := sc_uniform_source_l Z root.omega root.transitive
    model root.theory φ (by
      simp only [schema_read, φ]
      exact js_short_graph_code_delta_l ..)
    ρ (Fin.cases hnumberX (Fin.cases hpowerX (Fin.cases hKX (Fin.cases hPX (fun _ => root.cardinal_mem)))))
    hGX hpowerX (fun f hf => (codeExists f hf).imp fun U h => ⟨h.1, (sat f U).mpr h.2⟩)
  exact ⟨codes, hcodesX, fn, fun n D f g U hn space ff fg hf hg =>
    js_cover_short_graph_code_kernel_l Z root power product index hn space ff fg
      ((sat f U).mp (selected f U hf)) ((sat g U).mp (selected g U hg))⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
