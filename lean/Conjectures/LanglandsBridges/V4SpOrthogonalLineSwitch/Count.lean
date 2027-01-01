import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Transport
import Conjectures.LanglandsBridges.ThetaTrivialLineCentralizer

namespace OL

theorem count {k Γ L J : Type} [Field k] [CharZero k] [Group Γ]
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (B : Matrix L L k) (D : Matrix J J k) (σ : Rep k Γ L) (s : Γ → Matrix J J k)
    (hB : IsUnit B) (hb : B.transpose = B) (hp : preserve B (mat σ))
    (hn : ∀ x, fixed (mat σ) x → x = 0)
    (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k)
    (htu : T * U = 1) (hut : U * T = 1)
    (he : T.transpose * D * T = add B) (hi : ∀ g, s g * T = T * add (mat σ g)) :
    ((orth D s).Finite ↔ (orth B (mat σ)).Finite) ∧
    ((orth B (mat σ)).Finite → (orth D s).ncard = 2*(orth B (mat σ)).ncard) := by
  classical
  have h1 : (!![(1 : k)] : Matrix (Fin 1) (Fin 1) k) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hh := Conjectures.LanglandsBridges.ThetaTrivialLineCentralizer k Γ L B σ hB hb hp hn
  simp only [h1] at hh
  obtain ⟨hf, hc⟩ := transport (add B) D (fun g => add (mat σ g)) s T U htu hut he hi
  rw [hf, hc]
  refine ⟨⟨?_,fun h => (hh.2.1 h).1⟩,fun h => (hh.2.1 h).2⟩
  intro h
  apply (h.image (fun M => M.toBlocks₁₁)).subset
  intro X hx
  refine ⟨add X, ?_, Matrix.toBlocks_fromBlocks₁₁ _ _ _ _⟩
  apply Set.mem_of_eq_of_mem (show add X = Matrix.fromBlocks X 0 0
    (!![(1 : k)] : Matrix (Fin 1) (Fin 1) k) by rw [h1]; rfl)
  exact Set.ext_iff.mp hh.1 _ |>.mpr ⟨X,hx,1,one_pow _,rfl⟩

end OL
