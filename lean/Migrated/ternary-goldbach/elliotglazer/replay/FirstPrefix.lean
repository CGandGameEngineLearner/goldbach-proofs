import Power10Block00
import TernaryGoldbach.Statement

theorem binaryGoldbachThroughFirstBlock :
    TernaryGoldbach.BinaryGoldbachUpTo 1258291204 :=
  SmallGoldbach.prefix_of_covered SmallGoldbach.Power10.block0 (by decide)

#print axioms binaryGoldbachThroughFirstBlock
