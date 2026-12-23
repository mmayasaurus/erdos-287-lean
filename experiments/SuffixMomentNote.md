# Exact suffix-moment test

Let M be a prescribed right endpoint, and use offsets x=M-d in [0,D].
For each h>=0,
  1/(M-x) = sum_{j=0}^h x^j/M^(j+1)
             + x^(h+1)/(M^(h+1)(M-x)).
For N selected sites, the residual error is nonnegative and at most
N D^(h+1)/(M^(h+1)(M-D)). After the lower moments
T_j=sum x^j have been specified, the residual determines the integer
T_h within an interval of width N D^(h+1)/(M-D); when this is <1
the moment is forced. This is useful for checking a proposed prefix
or comparing two short suffixes with equal reciprocal mass.
It is not a method of forcing the unknown prefix.

For h=1, with N sites, endpoints 0,D and gaps 1 or 2, put
k=D-(N-1). The first moment equals N(N-1)/2 plus the sum of k
distinct weights in [1,N-1] (one per doubled gap). This gives minimum
N(N-1)/2+k(k+1)/2 and maximum N(N-1)/2+k(2N-k-1)/2. The possible
integer sums are contiguous, since adjacent swaps of a doubled and
single gap change the weight by one. Small exhaustive checks agree.

A two-site suffix with residual u/v must satisfy
u*a*(a+d)=v*(2*a+d), d in {1,2}. Thus
(ua-v)(u(a+d)-v)=v^2 and u^2*d^2+4*v^2 is a square. These are
exact identities and are independent of prime-row filters.

In a fixed-seed exploratory experiment, 5000 randomly constructed
gap-valid prefixes yielded 106 positive residuals in the mass
interval for the next two sites; none passed the square test.
At M=10^30+13 a synthetic suffix of 601 sites in width 1000
has its first four moments recoverable by successive exact floors.
Neither experiment changes the cutoff or proves an all-scale result.
