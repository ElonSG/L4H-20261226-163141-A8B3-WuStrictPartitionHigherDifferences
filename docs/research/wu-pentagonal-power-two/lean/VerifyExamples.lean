import WuPartitionRows
import PowerTwoPentagonal

namespace Wu

-- The two even cases evaluated by Lean executable arithmetic.
#guard (differenceRow 51 16).getD 35 0 == 3174
#guard (differenceRow 392 16).getD 376 0 == 1978590

end Wu
