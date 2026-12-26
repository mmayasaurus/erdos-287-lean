import TerminalEntropyFixture
import ActualNarrowContactFixture
open scoped BigOperators
namespace Erdos287

/-- The narrower [5,7] pool has one exceptional prime in 101..199,
versus six in [1,7]. The five removed exceptions are genuinely
ruled out by scarcity of attainable exact numerators. -/
theorem terminal_exception_six_to_one :
    possibleBadPrimes primeBand101 (numeratorValues narrowPool 420)={107} ∧
      possibleBadPrimes primeBand101 (numeratorValues fullPool7 420)={103,107,127,131,137,173} := by
  decide +kernel
#print axioms terminal_exception_six_to_one
end Erdos287
