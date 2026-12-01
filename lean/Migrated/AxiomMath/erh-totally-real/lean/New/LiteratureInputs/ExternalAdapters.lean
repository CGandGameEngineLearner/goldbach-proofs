import external

/-! # Proved adapters from the central literature declarations -/

namespace ERHLiteratureInputs

/-- The geometric input consumed by ERH, obtained from the sole external
averaged-Colmez declaration. There is no literature premise in this theorem. -/
theorem averagedColmez_from_external
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) :
    ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height :=
  averagedColmez_to_hAvg (External.averagedColmez k) P

end ERHLiteratureInputs
