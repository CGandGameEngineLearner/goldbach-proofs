import YesMetaZFC.Model.SetTheory.EM.ReverseRealization

/-! # 外延编码结构的项算子反编译

原有限程序直接在集合编码的关系中求值。V.3.1 的候选可以不良基，
此构造只使用其外延性和原弱 Skolem 图。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} (z : M.Models ZF)

/-- 标准根行的反编译统一读取任意外延关系的原名字赋值及弱 Skolem 值。 -/
private theoremₛ st_wsk_template_coded_l {ω a i n l F k : M.Domain} {m r : Nat}
    (hw : M.IsOmega ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP z)) ω a l F k)
    (hi : M.mem i ω) (nm : Num_d m n) (kr : Num_d r k) :
    ∃ φ : Formula 0 (m+2), φ.FreeClosed ∧
      ∀ {c X R B : M.Domain} (source : Smdl_d (kp_pair_l (ZF.modelsKP z)) c X R)
        (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.2.1)) (hB : M.mem B X),
      let N := smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.2.1
      let u : N.Domain := ⟨B,hB⟩
      ∀ (p : Fin m → N.Domain) {s}, Wt_seq_d (kp_pair_l (ZF.modelsKP z)) (fun j => (p j).val) s → ∀ y : N.Domain,
        Wsk_value_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s y.val ↔ St_value_d φ (fun _ => u) (Fin.lastCases u p) u y := by
  classical
  let kp := ZF.modelsKP z
  let v (j : M.Domain) : Term (m+2) :=
    if j = i then .bound (Fin.last (m+1))
    else if hj : M.mem j n then .bound (Classical.choose ((wt_num_members_l z.1 nm j).mp hj)).castSucc.castSucc
    else .bound (Fin.last m).castSucc
  have vc j : (v j).freeSupport = [] := by by_cases h : j = i <;> by_cases b : M.mem j n <;> simp [v,h,b]
  obtain_dep ⟨φ,fc,read⟩ := ssat_standard_l (kp_pair_l (ZF.modelsKP z)) z form.2.1 form.2.2 kr v vc
  refine ⟨φ,fc,?_⟩
  intro c X R B source ext hB
  dsimp only
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.2.1
  let u : N.Domain := ⟨B,hB⟩
  obtain_dep ⟨E,H,_,hE,hH,_,_,_,_⟩ := smdl_table_l (kp_pair_l (ZF.modelsKP z)) z source form
  have decode := read source ext hE hH
  intro p s seq
  let w : Fin (m+1) → N.Domain := Fin.lastCases u p
  have fs := seq.function_l (kp_pair_l (ZF.modelsKP z)) kp nm (fun j => (p j).property)
  obtain_dep ⟨f,hf,ff⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP z)) z (ω := ω) fs hB
  have pred (y : N.Domain) : Ssk_wit_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s y.val ↔ St_pred_d φ (fun _ => u) w y := by
    obtain_dep ⟨g,hg,fg⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP z)) z ff hi y.property
    let ρ := St_env_m (fun _ => u) w y
    refine (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 (num_mem_l z.1 hw nm) fs hf hg).trans ((satisfies_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 source form hE).trans
      (decode ρ g ((hE g).mpr fg) ?_))
    intro j hj
    by_cases e : j = i
    · have ev : (v j).eval ρ = y := by
        simp only [v,ite_eq_left e]
        exact Fin.lastCases_last (motive := fun _ => N.Domain) (last := y) (cast := w)
      exact (hg.2 j _).mpr (Or.inl ⟨e,congrArg Subtype.val ev⟩)
    · refine (hg.2 j _).mpr (Or.inr ⟨e,(hf.2 j _).mpr ⟨hj,?_⟩⟩)
      by_cases hn : M.mem j n
      · let q := Classical.choose ((wt_num_members_l z.1 nm j).mp hn)
        have ev : ((v j).eval ρ).val = (p q).val := by
          simp only [v,ite_eq_right e,dite_eq_left hn]
          change (Fin.lastCases (motive := fun _ => N.Domain) y w q.castSucc.castSucc).val = (p q).val
          rw [Fin.lastCases_castSucc]
          exact congrArg Subtype.val (Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := u) (cast := p) q)
        exact Or.inl ⟨hn,(seq.entries j _).mpr ⟨q,Classical.choose_spec ((wt_num_members_l z.1 nm j).mp hn),ev.symm⟩⟩
      · have ev : ((v j).eval ρ).val = B := by
          simp only [v,ite_eq_right e,dite_eq_right hn]
          change (Fin.lastCases (motive := fun _ => N.Domain) y w (Fin.last m).castSucc).val = B
          rw [Fin.lastCases_castSucc]
          exact congrArg Subtype.val (Fin.lastCases_last (motive := fun _ => N.Domain) (last := u) (cast := p))
        exact Or.inr ⟨hn,ev⟩
  have unique (y : N.Domain) : Wsk_unique_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s y.val ↔ St_unique_d φ (fun _ => u) w y :=
    ⟨fun h => ⟨(pred y).mp h.2.1,fun b hb => Subtype.ext (h.2.2 b.val b.property ((pred b).mpr hb))⟩,
     fun h => ⟨y.property,(pred y).mpr h.1,fun b hb h_b => congrArg Subtype.val (h.2 ⟨b,hb⟩ ((pred ⟨b,hb⟩).mp h_b))⟩⟩
  have eu : (∃ y, Wsk_unique_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s y) ↔ ∃ y, St_unique_d φ (fun _ => u) w y :=
    ⟨fun ⟨y,hy⟩ => ⟨⟨y,hy.1⟩,(unique ⟨y,hy.1⟩).mp hy⟩,fun ⟨y,hy⟩ => ⟨y.val,(unique y).mpr hy⟩⟩
  intro y
  have same : y.val = B ↔ y = u := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  exact or_congr (unique y) (and_congr (not_congr eu) same)


private theoremₛ st_coded_value_app_l {ω c X R u C S T D K : M.Domain}
    (hw : M.IsOmega ω) (source : Smdl_d (kp_pair_l (ZF.modelsKP z)) c X R) (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X u C S T D K)
    {G : Type v} {n : Nat} {φ : Formula 0 (n+1)} (closed : φ.FreeClosed) :
    let N := smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.2.1
    let d : N.Domain := ⟨u,weak.point⟩
    ∃ l : St_label_m (kp_pair_l (ZF.modelsKP z)) ω T, ∀ (seed : G → M.Domain) (t : Fin n → Wt_term_m G (St_label_m (kp_pair_l (ZF.modelsKP z)) ω T))
      (p : Fin n → N.Domain) (x : N.Domain),
      (∀ i, Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K seed (St_realize_m (kp_pair_l (ZF.modelsKP z)) (t i)) (p i).val) →
      St_value_d φ (fun _ => d) p d x → Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K seed (St_realize_m (kp_pair_l (ZF.modelsKP z)) (.app l n t)) x.val := by
  obtain_dep ⟨⟨d,ψ,fc,l,raw⟩,arity,same⟩ := st_label_exists_l (kp_pair_l (ZF.modelsKP z)) z hw weak φ closed
  change d = n at arity
  subst d
  change HEq ψ φ at same
  cases same
  obtain_dep ⟨a,i,li,code⟩ := raw
  refine ⟨⟨n,φ,fc,l,a,i,li,code⟩,?_⟩
  intro seed t p x values value
  obtain_dep ⟨s,seq⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP z)) (ZF.modelsKP z) (fun j => (p j).val)
  obtain_dep ⟨k,hk⟩ := num_exists_l (ZF.modelsKP z) n
  obtain_dep ⟨q,lq⟩ := (kp_pair_l (ZF.modelsKP z)).total l.val s
  have hs := (weak.params s).mpr ⟨k,num_mem_l z.1 hw hk,seq.function_l (kp_pair_l (ZF.modelsKP z)) (ZF.modelsKP z) hk
    (fun j => (p j).property)⟩
  have hq := (weak.domain q).mpr ⟨l.val,l.property,s,hs,lq⟩
  have pad := st_pad_self_l (⟨u,weak.point⟩ : (smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.2.1).Domain) p
  have vx := (code.value_l (kp_pair_l (ZF.modelsKP z)) z hw source ⟨u,weak.point⟩ x p (fun _ => ⟨u,weak.point⟩) seq).mpr
    (pad.symm ▸ value)
  exact_pack ⟨fun j => (p j).val,s,q,values,seq,lq,
    (weak.spec q x.val).mpr ⟨hq,a,i,l.val,s,li,lq,vx⟩⟩

/-- 一个固定的平坦公式算子在两侧可使用同一个嵌套项。标签与默认值节点在
    给定序数赋值前选定，随后所有参数图都按同一项计算。 -/
theoremₛ st_wsk_coded_term_l {ω c X R B a i n l F k C S T D K : M.Domain} {m r : Nat} {G : Type v}
    (hw : M.IsOmega ω) (source : Smdl_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.2.1))
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X B C S T D K)
    (form hi nm kr) :
    ∃ d t : St_label_m (kp_pair_l (ZF.modelsKP z)) ω T, ∀ (ρ : G → M.Domain) (b : Fin m → G)
      (_bX : ∀ j, M.mem (ρ (b j)) X) {s x}, M.mem x X → Wt_seq_d (kp_pair_l (ZF.modelsKP z)) (ρ ∘ b) s →
      Wsk_value_d (kp_pair_l (ZF.modelsKP z)) ω c X B a i s x →
      Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K ρ (St_realize_m (kp_pair_l (ZF.modelsKP z)) (.app t (m+1) (Fin.lastCases (.app d 0 Fin.elim0) fun j => .gen (b j)))) x := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.2.1
  let u : N.Domain := ⟨B,weak.point⟩
  obtain_dep ⟨φ,fc,read⟩ := st_wsk_template_coded_l z hw form hi nm kr
  obtain_dep ⟨d,dval⟩ := st_coded_value_app_l z hw source weak (G := G) (φ := (.falsum : Formula 0 1)) True.intro
  obtain_dep ⟨t,tval⟩ := st_coded_value_app_l z hw source weak (G := G) fc
  refine ⟨d,t,?_⟩
  intro ρ b bX s x hx seq vx
  let p : Fin m → N.Domain := fun j => ⟨ρ (b j),bX j⟩
  let w : Fin (m+1) → N.Domain := Fin.lastCases u p
  let y : N.Domain := ⟨x,hx⟩
  have vy := (read source ext weak.point p seq y).mp vx
  have v₀ := dval ρ Fin.elim0 Fin.elim0 u (fun j => Fin.elim0 j) (Or.inr ⟨fun ⟨_,h⟩ => h.1,rfl⟩)
  refine tval ρ _ w y (fun j => ?_) vy
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [w,Fin.lastCases_last] using v₀
  · simp only [Fin.lastCases_castSucc,St_realize_m,Wt_eval_d]
    change (w j.castSucc).val = ρ (b j)
    exact congrArg Subtype.val (Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := u) (cast := p) j)

end YesMetaZFC.SetTheory.Internal
