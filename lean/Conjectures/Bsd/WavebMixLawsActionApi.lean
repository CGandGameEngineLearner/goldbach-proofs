import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15.Mix

theorem Conjectures.Bsd.WavebMixLawsActionApi : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} {a : ℕ} [W.Strict] [W.Here] (M : Conjectures.Bsd.MegaC14C15.Mix T W a) [M.Laws] (gs : Conjectures.Bsd.MegaC14C15.GaugeSpec T.E) [M.Action gs], M.obj ⊥ 0 = 1 ∧ (∀ {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a}, b.Valid → (M.pen b).supp = b.axes ∧ (M.pen b).dom = b.dom) ∧ (∀ {b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q R : Conjectures.Bsd.SeedEcTower.HMat ℕ}, b.Apart c → b.OK Q → c.OK R → M.obj (b ⊔ c) (Q + R) = M.obj b Q * M.obj c R) ∧ (∀ {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q : Conjectures.Bsd.SeedEcTower.HMat ℕ}, b.OK Q → M.mult b Q 0 1 = (W.η.ob (M.obj b Q)).id) ∧ (∀ {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q d : Conjectures.Bsd.SeedEcTower.HMat ℕ}, b.Fits Q d → M.mult b Q d 0 = (W.η.ob (M.obj b (Q - d))).zero (W.η.ob (M.obj b Q))) ∧ (∀ {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q d e : Conjectures.Bsd.SeedEcTower.HMat ℕ} {m n : Conjectures.Bsd.MegaC14C15.LitMult T.E}, b.Fits Q d → b.Fits (Q - d) e → Conjectures.Bsd.MegaC14C15.LitMult.Adm gs d m → Conjectures.Bsd.MegaC14C15.LitMult.Adm gs e n → M.mult b Q (d + e) (m * n) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (M.mult b Q d m) (M.mult b (Q - d) e n)) ∧ (∀ {b : Conjectures.Bsd.MegaC14C15.Mix.Frame a} {Q d : Conjectures.Bsd.SeedEcTower.HMat ℕ} {m n : Conjectures.Bsd.MegaC14C15.LitMult T.E}, b.Fits Q d → Conjectures.Bsd.MegaC14C15.LitMult.Adm gs d m → Conjectures.Bsd.MegaC14C15.LitMult.Adm gs d n → M.mult b Q d (m + n) = M.mult b Q d m + M.mult b Q d n)) := by
  intro T W a _ _ M _ gs _
  exact ⟨Laws.unit (M := M),fun hb => ⟨Laws.supp (M := M) hb,Laws.dom (M := M) hb⟩,
    Laws.obj_add (M := M),Action.mult_one (M := M) (gs := gs),Action.mult_zero (M := M) (gs := gs),
    Action.mult_mul (M := M) (gs := gs),Action.mult_add (M := M) (gs := gs)⟩
