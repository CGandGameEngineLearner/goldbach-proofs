-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HasseNormTensor
theorem ClassFieldsTheory.hasseNorm : DefiniteUnitaryGroup.HasseNorm := ClassFieldsTheory.hasseNormI ClassFieldsTheory.secondInequality_holds
