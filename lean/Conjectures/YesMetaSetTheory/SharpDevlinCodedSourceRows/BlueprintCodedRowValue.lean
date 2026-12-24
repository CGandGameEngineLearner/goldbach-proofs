import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintLongDecode
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedOperator

/-! # 外延编码结构上的原平坦项行

双向读取原项编码与同一弱 Skolem 求值。在任意编码外延关系上，
一个平坦行的嵌套项代表独立于支撑的赋值。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 任意覆盖支撑的真实赋值下，编译出的平坦项读取原标准项值。 -/
theoremₛ Bl_code_d.coded_value_l {ω B α T o p l w f c X R U V D K H Q}
    (hw : M.IsOmega ω) (ne : o ≠ p) (source : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.2.1))
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B U V T D K) (subB : M.MemberSubset B X) (subH : M.MemberSubset H X)
    (ff : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q H) {s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T}
    (code : Bl_code_d Z o p l w s)
    (v : {x // M.mem x B} ⊕ {x // M.mem x α} → M.Domain)
    (bc : ∀ a, v (.inl a) = a.val) (oc : ∀ a, a ∈ s.ord_support → Rd_entry_d a.val (v (.inr a)) f)
    {x} (ev : Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x) :
    Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K v (St_realize_m (kp_pair_l (ZF.modelsKP Z)) s) x := by
  obtain_dep ⟨b,r,t,d,bs,expand,tags,word,a,i,li,lc⟩ := code
  obtain_dep ⟨w',q,rel,inst,lq,vx⟩ := ev
  have vx := (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) li lq).mp vx
  have hx : M.mem x X := vx.elim (fun h => h.1) (fun h => h.2 ▸ weak.point)
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.2.1
  let u : N.Domain := ⟨B,weak.point⟩
  let e : Fin (b.length + r.length) → M.Domain := v ∘ wt_parameter_gen_l b r
  have ex j : M.mem (e j) X := by
    refine Fin.addCases (motive := fun j => M.mem (e j) X) ?_ ?_ j
    · intro k
      simpa [e,wt_parameter_gen_l] using subH _ (ff.output_mem_of_pairMember (oc _ ((bs _).mp (List.get_mem b k))))
    · intro k
      simpa [e,wt_parameter_gen_l,bc] using subB _ (r.get k).property
  let v₀ : Fin (b.length + r.length + 1) → N.Domain := Fin.lastCases u (fun j => ⟨e j,ex j⟩)
  have vLast : v₀ (Fin.last _) = u := Fin.lastCases_last (motive := fun _ => N.Domain) ..
  have vCast j : v₀ j.castSucc = ⟨e j,ex j⟩ := Fin.lastCases_castSucc (motive := fun _ => N.Domain) ..
  have letter j y : Ep_read_d o p f (d j) y ↔ (v₀ j).val = y := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have tg := tags (Fin.last _)
      simp only [bl_args_l,Fin.lastCases_last,bl_tag_d,Sum.elim_inl] at tg
      rw [vLast]
      constructor
      · rintro (h | ⟨_,h,_⟩)
        · simpa [v₀,u] using (kpair_injective_l M tg h).2
        · exact (ne (kpair_injective_l M tg h).1).elim
      · intro eq
        exact Or.inl ((show B = y by simpa [v₀,u] using eq) ▸ tg)
    · rw [vCast]
      refine Fin.addCases ?_ ?_ j
      · intro k
        have tp : KPair_d M (d (Fin.castAdd r.length k).castSucc) p (b.get k).val := by
          simpa [bl_args_l,wt_parameter_gen_l,bl_tag_d] using tags (Fin.castAdd r.length k).castSucc
        have kv := oc (b.get k) ((bs _).mp (List.get_mem b k))
        have ke : e (Fin.castAdd r.length k) = v (.inr (b.get k)) := by simp [e,wt_parameter_gen_l]
        constructor
        · rintro (h | ⟨j,h,jy⟩)
          · exact (ne (kpair_injective_l M h tp).1).elim
          · obtain_dep ⟨_,eq⟩ := kpair_injective_l M tp h
            exact ke.trans (ff.1.2 _ _ _ kv (eq.symm ▸ jy))
        · intro eq
          exact Or.inr ⟨_,tp,(ke.symm.trans eq) ▸ kv⟩
      · intro k
        have to : KPair_d M (d (Fin.natAdd b.length k).castSucc) o (r.get k).val := by
          simpa only [bl_args_l,Fin.lastCases_castSucc,wt_parameter_gen_l,Fin.addCases_right,
            Sum.map_inl,bl_tag_d,Sum.elim_inl] using tags (Fin.natAdd b.length k).castSucc
        have into : e (Fin.natAdd b.length k) = (r.get k).val := by simp [e,wt_parameter_gen_l,bc]
        constructor
        · rintro (h | ⟨_,h,_⟩)
          · exact into.trans (kpair_injective_l M to h).2
          · exact (ne (kpair_injective_l M to h).1).elim
        · intro eq
          exact Or.inl ((into.symm.trans eq) ▸ to)
  have seq : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) (fun j => (v₀ j).val) w' := by
    refine ⟨rel,fun n y => (inst n y).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,na,ay⟩
      obtain_dep ⟨j,nj,eq⟩ := (word.entries n a).mp na
      exact ⟨j,nj,(letter j y).mp (eq.symm ▸ ay)⟩
    · rintro ⟨j,nj,jy⟩
      exact ⟨d j,(word.entries n _).mpr ⟨j,nj,rfl⟩,(letter j y).mpr jy⟩
  let y : N.Domain := ⟨x,hx⟩
  have got := (lc.value_l (kp_pair_l (ZF.modelsKP Z)) Z hw source u y v₀ (fun _ => u) seq).mp vx
  rw [st_pad_self_l] at got
  have sat (y : N.Domain) : St_pred_d (bl_term_m Z t) (fun _ => u) v₀ y ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) y.val := by
    let σ := St_env_m (fun _ => u) v₀ y
    have hB : (Term.bound (Fin.last _).castSucc : Term (b.length + r.length + 1 + 1)).eval σ = u := by
      change Fin.lastCases y v₀ (Fin.last _).castSucc = u
      rw [Fin.lastCases_castSucc]
      exact vLast
    have read := st_term_sat_l (kp_pair_l (ZF.modelsKP Z)) Z hw source u weak ext t σ
      (fun j => .bound j.castSucc.castSucc) (.bound (Fin.last _).castSucc) (.bound (Fin.last _)) hB
    have es : (fun j : Fin (b.length + r.length) =>
        ((Term.bound j.castSucc.castSucc : Term (b.length + r.length + 1 + 1)).eval σ).val) = e := by
      funext j
      change (Fin.lastCases (motive := fun _ => N.Domain) y v₀ j.castSucc.castSucc).val = e j
      rw [Fin.lastCases_castSucc,vCast]
    have ey : (Term.bound (Fin.last _) : Term (b.length + r.length + 1 + 1)).eval σ = y :=
      Fin.lastCases_last (motive := fun _ => N.Domain) ..
    exact read.trans (by rw [es,ey])
  have val : Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) y.val := by
    rcases got with got | ⟨bad,_⟩
    · exact (sat y).mp got.1
    · obtain_dep ⟨x,hx,ev⟩ := wt_eval_total_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hw weak e ex (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t)
      exact (bad ⟨⟨x,hx⟩,(sat ⟨x,hx⟩).mpr ev,fun a ha => Subtype.ext
        (wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 e _ ((sat a).mp ha) ev)⟩).elim
  exact expand ▸ (st_eval_rename_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 (wt_parameter_gen_l b r) v t x).mpr val


variable {ω B α T : M.Domain}

theoremₛ Bl_code_d.coded_row_read_l {ω c X R B α T K H o p l w C S D : M.Domain}
    (hw : M.IsOmega ω) (ne : o ≠ p) (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1)) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
    {s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T} (code : Bl_code_d Z o p l w s) :
    Bl_row_read_d Z ω c X B α T K H o p l w s := by
  refine ⟨fun h => (code.covers_l Z ne).mp h, ?_⟩
  intro f Q ff cover e bc oc x ev
  refine Bl_code_d.coded_value_l Z hw ne src ext weak BX HX ff (s := s) code e bc ?_ ev
  intro a ha
  obtain_dep ⟨y, hy⟩ := (code.covers_l Z ne).mp cover a ha
  exact (oc a y hy).symm ▸ hy

private theoremₛ bl_coded_default_term_l {c X R C S D K : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K) :
    ∃ s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), s.ord_support = [] ∧ ∀ e : ((({a : M.Domain // M.mem a B})) ⊕ (({a : M.Domain // M.mem a α}))) → M.Domain,
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP Z)) s) B := by
  obtain_dep ⟨⟨n, φ, fc, l, hc⟩, arity, same⟩ :=
    st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak (.falsum : Formula 0 1) True.intro
  change n = 0 at arity
  subst n
  change HEq φ (.falsum : Formula 0 1) at same
  cases same
  obtain_dep ⟨a, i, li, cd⟩ := hc
  let L : St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T := ⟨0, .falsum, fc, l, a, i, li, cd⟩
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1
  let v : Fin 0 → N.Domain := Fin.elim0
  let b : N.Domain := ⟨B, weak.point⟩
  obtain_dep ⟨s, seq⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) (fun j => (v j).val)
  obtain_dep ⟨zero, hz⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain_dep ⟨q, lq⟩ := (kp_pair_l (ZF.modelsKP Z)).total l.val s
  have hs := (weak.params s).mpr ⟨zero, num_mem_l Z.1 hw hz,
    seq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hz (fun j => (v j).property)⟩
  have hq := (weak.domain q).mpr ⟨l.val, l.property, s, hs, lq⟩
  have value := (cd.value_l (kp_pair_l (ZF.modelsKP Z)) Z hw src b b v (fun _ => b) seq).mpr
    (Or.inr ⟨fun ⟨_, h⟩ => h.1, rfl⟩)
  have qb := (weak.value_l (kp_pair_l (ZF.modelsKP Z)) li lq).mpr ⟨hq, value⟩
  exact ⟨.app L 0 Fin.elim0, by simp [Wt_term_m.ord_support],
    fun _ => ⟨fun j => (v j).val, s, q, fun j => Fin.elim0 j, seq, lq, qb⟩⟩

private theoremₛ bl_coded_instantiated_word_l {n : Nat} {a v : Fin n → M.Domain}
    {o p w f s : M.Domain} (word : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) a w) (rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) s)
    (inst : Ep_inst_d o p w f s)
    (slots : ∀ i y, Ep_read_d o p f (a i) y ↔ v i = y) :
    Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) v s := by
  refine ⟨rel, fun i y => (inst i y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨b, ib, by₀⟩
    obtain ⟨j, nj, rfl⟩ := (word.entries i b).mp ib
    exact ⟨j, nj, (slots j y).mp by₀⟩
  · rintro ⟨j, nj, jy⟩
    exact ⟨a j, (word.entries i _).mpr ⟨j, nj, rfl⟩, (slots j y).mpr jy⟩

variable {c X R C S D K H o p B₀ A W l w : M.Domain}
  (hw : M.IsOmega ω) (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
  (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1))
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
  (abc : Ep_alphabet_d α B₀ A o p)
  (base : ∀ b, M.mem b B₀ → M.mem b B ∨ b = B)

include hw src ext weak BX HX abc base in
/-- 标准自然数给出有限参数词和公式根行。默认点 B 由零元项给出。 -/
theoremₛ bl_coded_row_decode_l (standard : Omega_std_d ω)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A W) (lT : M.mem l T) (wW : M.mem w W) :
    ∃ s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), Bl_row_read_d Z ω c X B α T K H o p l w s := by
  obtain_dep ⟨n, hn, fn⟩ := (words w).mp wW
  obtain_dep ⟨m, nm⟩ := standard n hn
  obtain_dep ⟨a, ha, i, hi, li⟩ := (weak.labels l).mp lT
  obtain_dep ⟨len, P, r, form⟩ := (weak.codes a).mp ha
  have rω := hw.transitive (ZF.modelsKP Z) len form.2.1.1 r form.2.2
  obtain_dep ⟨k, kr⟩ := standard r rω
  obtain_dep ⟨letters, word, inside⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nm fn
  obtain_dep ⟨b0, empty, default⟩ := bl_coded_default_term_l Z (α := α) hw src weak
  obtain_dep ⟨d, t, decode⟩ := st_wsk_coded_term_l Z (G := Fin m) hw src ext weak form hi nm kr
  let tag (a : M.Domain) : (((({a : M.Domain // M.mem a B})) ⊕ (({a : M.Domain // M.mem a α}))) ⊕ Unit) → Prop
    | .inl (.inl b) => KPair_d M a o b.val
    | .inl (.inr j) => KPair_d M a p j.val
    | .inr _ => KPair_d M a o B
  obtain_dep ⟨b, tb⟩ := wt_collect_l (fun j : Fin m => show ∃ g, tag (letters j) g from by
    rcases (abc.read _).mp (inside j) with ⟨x, hx, code⟩ | ⟨a, ha, code⟩
    · rcases base x hx with hx | rfl
      · exact ⟨.inl (.inl ⟨x, hx⟩), code⟩
      · exact ⟨.inr (), code⟩
    · exact ⟨.inl (.inr ⟨a, ha⟩), code⟩)
  let arg : ((({a : M.Domain // M.mem a B})) ⊕ (({a : M.Domain // M.mem a α}))) ⊕ Unit → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := Sum.elim Wt_term_m.gen (fun _ => b0)
  let args : Fin m → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := arg ∘ b
  let s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := .app t (m+1) (Fin.lastCases (.app d 0 Fin.elim0) args)
  have uses (j : Fin m) {a : ({a : M.Domain // M.mem a α})} (hj : b j = .inl (.inr a)) : Bl_uses_d p w a.val := by
    obtain_dep ⟨v, nv⟩ := num_exists_l (ZF.modelsKP Z) j.val
    have h : tag (letters j) (.inl (.inr a)) := hj ▸ tb j
    exact ⟨v, letters j, (word.entries v _).mpr ⟨j, nv, rfl⟩, h⟩
  have supported {a : ({a : M.Domain // M.mem a α})} (ha : a ∈ s.ord_support) : Bl_uses_d p w a.val := by
    let ts : Fin (m+1) → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := Fin.lastCases (.app d 0 Fin.elim0) args
    change a ∈ (List.ofFn fun i => (ts i).ord_support).flatten at ha
    obtain ⟨L, hL, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
    revert ha
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [ts, Wt_term_m.ord_support]
    · simp only [ts, Fin.lastCases_castSucc]
      cases hj : b j with
      | inl g =>
        cases g with
        | inl x => simp [args, arg, hj, Wt_term_m.ord_support]
        | inr δ =>
          intro ha
          have e : a = δ := by simpa [args, arg, hj, Wt_term_m.ord_support] using ha
          exact uses j (e.symm ▸ hj)
      | inr u => simp [args, arg, hj, empty]
  refine ⟨s, fun hf a ha => hf a.val (supported ha), ?_⟩
  intro f Q ff hf e bc oc x ev
  obtain_dep ⟨v, q, rel, inst, qv, choice⟩ := ev
  have value := (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) li qv).mp choice
  have hx : M.mem x X := value.elim And.left (fun h => h.2 ▸ weak.point)
  let read : ((({a : M.Domain // M.mem a B})) ⊕ (({a : M.Domain // M.mem a α}))) ⊕ Unit → M.Domain := Sum.elim e (fun _ => B)
  let vals : Fin m → M.Domain := read ∘ b
  have slot (j : Fin m) (y : M.Domain) : Ep_read_d o p f (letters j) y ↔ vals j = y := by
    have fixed (b₁ : M.Domain) (h₀ : KPair_d M (letters j) o b₁) :
        Ep_read_d o p f (letters j) y ↔ b₁ = y :=
      ⟨fun h => h.elim (fun hy => (kpair_injective_l M h₀ hy).2)
        (fun ⟨_, h', _⟩ => (abc.distinct (kpair_injective_l M h₀ h').1).elim),
        fun h => Or.inl (h ▸ h₀)⟩
    cases hj : b j with
    | inl g =>
      cases g with
      | inl b₁ =>
        have h₀ : tag (letters j) (.inl (.inl b₁)) := hj ▸ tb j
        simpa [vals, read, hj, bc] using fixed b₁.val h₀
      | inr δ =>
        have h₀ : tag (letters j) (.inl (.inr δ)) := hj ▸ tb j
        have eq : vals j = e (.inr δ) := by simp [vals, read, hj]
        rw [eq]
        constructor
        · rintro (h' | ⟨a, h', ay⟩)
          · exact (abc.distinct (kpair_injective_l M h' h₀).1).elim
          · exact oc δ y ((kpair_injective_l M h' h₀).2 ▸ ay)
        · intro ey
          obtain_dep ⟨z, dz⟩ := hf _ (uses j hj)
          exact Or.inr ⟨δ.val, h₀, ((oc δ z dz).symm.trans ey) ▸ dz⟩
    | inr u =>
      have h₀ : tag (letters j) (.inr u) := hj ▸ tb j
      simpa [vals, read, hj] using fixed B h₀
  have vX (j : Fin m) : M.mem (vals j) X := by
    cases hj : b j with
    | inl g =>
      cases g with
      | inl b₁ => simpa [vals, read, hj, bc] using BX _ b₁.property
      | inr δ =>
        obtain_dep ⟨y, hy⟩ := hf _ (uses j hj)
        have eq : vals j = y := by simpa [vals, read, hj] using oc δ y hy
        exact eq.symm ▸ HX y (ff.output_mem_of_pairMember hy)
    | inr u => simpa [vals, read, hj] using weak.point
  have seq := bl_coded_instantiated_word_l Z word rel inst slot
  obtain_dep ⟨xs, vs, pr, sub, hvs, hp, px⟩ := decode vals id vX hx seq value
  change Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP Z)) (.app t (m+1)
    (Fin.lastCases (.app d 0 Fin.elim0) args))) x
  refine ⟨xs, vs, pr, ?_, hvs, hp, px⟩
  intro j
  have valueAt := sub j
  revert valueAt
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.lastCases_last]
    intro h
    obtain_dep ⟨rs, rs₀, q₀, _, p₀, cq, vx⟩ := h
    exact ⟨rs, rs₀, q₀, fun j => Fin.elim0 j, p₀, cq, vx⟩
  · simp only [Fin.lastCases_castSucc, St_realize_m, Wt_eval_d]
    intro h
    change xs i.castSucc = vals i at h
    rw [h]
    cases hi : b i with
    | inl g => simp [args, arg, vals, read, hi, St_realize_m, Wt_eval_d]
    | inr u => simpa [args, arg, vals, read, hi] using default e

end YesMetaZFC.SetTheory.Internal
