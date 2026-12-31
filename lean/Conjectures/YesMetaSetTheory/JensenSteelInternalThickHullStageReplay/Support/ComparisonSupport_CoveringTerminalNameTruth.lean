import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDeltaCompile

/-! # 末端有限名字在共同载体中的真值

把原带谓词公式的有界矩阵读成普通隶属公式，外层见证仍在比较终点
载体内取值。这样可在含有该载体和谓词迹的共同层中读取同一求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

private noncomputable def js_cover_sb_m : {n d : Nat} → Sb_src n → Term d →
    (Fin n → Term d) → Formula 1 d
  | _, _, .top, _, _ => .truth
  | _, _, .eq i j, _, v => Formula.extensionalEq (v i) (v j)
  | _, _, .mem i j, _, v => .mem (v i) (v j)
  | _, _, .pred i, A, v => .mem (v i) A
  | _, _, .neg s, A, v => .neg (js_cover_sb_m s A v)
  | _, _, .nor s t, A, v => .neg (.disj (js_cover_sb_m s A v) (js_cover_sb_m t A v))
  | _, _, .ex i s, A, v =>
    Formula.existsMem (v i) (js_cover_sb_m s A.weaken (Fin.cases .newest (fun j => (v j).weaken)))

private theoremₛ js_cover_sb_delta_l {n d} (s : Sb_src n) (A : Term d) (v : Fin n → Term d) :
    (js_cover_sb_m s A v).IsDelta0 := by
  induction s generalizing d with
  | top => exact .truth
  | eq i j => exact .atom ..
  | mem i j => exact .mem ..
  | pred i => exact .mem ..
  | neg s ih => exact .neg (ih A v)
  | nor s t ih jh => exact .neg (.disj (ih A v) (jh A v))
  | ex i s ih => exact .existsMem _ (ih _ _)

private theoremₛ js_cover_sb_closed_l {n d} (s : Sb_src n) (A : Term d) (v : Fin n → Term d)
    (cA : A.freeSupport = []) (cv : ∀ i, (v i).freeSupport = []) :
    (js_cover_sb_m s A v).FreeClosed := by
  induction s generalizing d with
  | top => trivial
  | eq i j => exact (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨cv i, cv j⟩
  | mem i j => exact ⟨cv i, cv j⟩
  | pred i => exact ⟨cv i, cA⟩
  | neg s ih => exact ih A v cA cv
  | nor s t ih jh => exact ⟨ih A v cA cv, jh A v cA cv⟩
  | ex i s ih =>
    apply (Formula.existsMem_freeClosed ..).mpr
    exact ⟨cv i, ih A.weaken _ (by simpa only [Definitional.Term.freeSupport_weaken] using cA)
      (Fin.cases rfl (fun j => by
        change (v j).weaken.freeSupport = []
        exact (Definitional.Term.freeSupport_weaken (v j)).trans (cv j)))⟩

private theoremₛ js_cover_sb_sat_l (e : Extensional M) {n d} (s : Sb_src n)
    (A : Term d) (v : Fin n → Term d) (ρ : Env M d) :
    Formula.satisfies ρ (js_cover_sb_m s A v) ↔ s.read (A.eval ρ) (fun i => (v i).eval ρ) := by
  induction s generalizing d with
  | top => simp only [js_cover_sb_m, Sb_src.read, Formula.satisfies_truth_iff]
  | eq i j => exact Formula.satisfies_extensionalEq_iff_eq e ρ (v i) (v j)
  | mem i j => exact Formula.satisfies_mem_iff ρ (v i) (v j)
  | pred i => exact Formula.satisfies_mem_iff ρ (v i) A
  | neg s ih => simpa only [js_cover_sb_m, Sb_src.read, Formula.satisfies_neg_iff] using not_congr (ih A v ρ)
  | nor s t ih jh =>
    simpa only [js_cover_sb_m, Sb_src.read, Formula.satisfies_neg_iff, Formula.satisfies_disj_iff]
      using not_congr (or_congr (ih A v ρ) (jh A v ρ))
  | ex i s ih =>
    rw [js_cover_sb_m, Formula.satisfies_existsMem_iff, Sb_src.read]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    have terms : (fun j => ((Fin.cases .newest (fun l => (v l).weaken) j : Term (d+1)).eval (ρ.push x))) =
        Fin.cases x (fun l => (v l).eval ρ) :=
      funext (Fin.cases rfl (fun j => Definitional.Term.eval_weaken ρ x (v j)))
    simpa only [Definitional.Term.eval_weaken, terms] using
      ih A.weaken (Fin.cases .newest (fun j => (v j).weaken)) (ρ.push x)

/-- 把原 Σ₁ 式解释成普通有界式。载体限制原存在量词，实际谓词迹解释
    对角原子，原有界矩阵仍逐项保留。 -/
theoremₛ js_cover_sigma_bounded_l (k : M.Models KP) {c H B R}
    (hs : Spred_d (kp_pair_l k) c H B R) (tr : M.TransitiveSet H)
    {n d} {p : Formula 1 n} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (T A : Term d) (v : Fin n → Term d)
    (cT : T.freeSupport = []) (cA : A.freeSupport = []) (cv : ∀ i, (v i).freeSupport = []) :
    ∃ q : Formula 1 d, q.FreeClosed ∧ q.IsDelta0 ∧
      ∀ (ρ : Env M d), T.eval ρ = H → A.eval ρ = B →
        ∀ (η : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) n),
          (∀ i, (v i).eval ρ = (η.bound i).val) →
          (Formula.satisfies ρ q ↔ Formula.satisfies η p) := by
  induction hp generalizing d with
  | bounded hp =>
    obtain ⟨s, read⟩ := pr_delta_src_l (kp_pair_l k) k hp cp
    refine ⟨js_cover_sb_m s A v, js_cover_sb_closed_l s A v cA cv, js_cover_sb_delta_l s A v,
      fun ρ _ hA η same => ?_⟩
    exact (js_cover_sb_sat_l k.1 s A v ρ).trans (by simpa only [hA, funext same] using read hs tr η)
  | @existsE n p hp ih =>
    let w : Fin (n+1) → Term (d+1) := Fin.cases .newest (fun i => (v i).weaken)
    obtain ⟨q, cq, dq, read⟩ := ih cp T.weaken A.weaken w
      (by simpa only [Definitional.Term.freeSupport_weaken] using cT)
      (by simpa only [Definitional.Term.freeSupport_weaken] using cA)
      (Fin.cases rfl (fun i => by
        change (v i).weaken.freeSupport = []
        exact (Definitional.Term.freeSupport_weaken (v i)).trans (cv i)))
    refine ⟨Formula.existsMem T q, (Formula.existsMem_freeClosed ..).mpr ⟨cT, cq⟩,
      .existsMem T dq, fun ρ hT hA η same => ?_⟩
    rw [Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff, hT]
    have body (x : M.Domain) (hx : M.mem x H) :
        Formula.satisfies (ρ.push x) q ↔ Formula.satisfies (η.push ⟨x, hx⟩) p :=
      read (ρ.push x) (by simpa only [Definitional.Term.eval_weaken] using hT)
        (by simpa only [Definitional.Term.eval_weaken] using hA) (η.push ⟨x, hx⟩)
        (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken ρ x (v i)).trans (same i)))
    exact ⟨fun ⟨x, hx, qx⟩ => ⟨⟨x, hx⟩, (body x hx).mp qx⟩,
      fun ⟨x, px⟩ => ⟨x.val, x.property, (body x.val x.property).mpr px⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
