\\ Main-session check of Theorem B (own code). Ladder N_0 = 2, N_{j+1} = (2(N_j + (j mod 2)) - 1)^r, r odd.
\\ For n = N_J and i = 0..L find, by direct modular arithmetic, the offset o_i with |o_i| minimal and N_{J-i} | n + o_i.
\\ Check: offsets distinct, max |o_i| (window half-length) is independent of J, and log(prod N_{J-i})/log n -> sum r^-i.
Br(x,r)={my(f=factor(x)); prod(i=1,#f~, if(f[i,2]>=r, f[i,1]^f[i,2], 1))};
{forstep(r=3,5,2,
  my(N=vector(7)); N[1]=2; for(j=1,6, N[j+1]=(2*(N[j]+((j-1)%2))-1)^r);
  for(J=4,7, for(L=1,J-2,
    my(o=vector(L+1), n=N[J]);
    for(i=0,L, my(M=N[J-i], x=(-n)%M); if(x>M/2, x-=M); o[i+1]=x);
    my(dist = #Set(o)==L+1, half=vecmax(abs(o)), ex=log(prod(i=0,L,N[J-i]))/log(n));
    if(J==7 || L==1, printf("r=%d J=%d L=%d offsets=%s distinct=%d window half-length=%s exponent=%.5f  (sum r^-i = %.5f)\n", r, J-1, L, if(half<10^12,Str(o),"(big)"), dist, if(half<10^12,half,Str("~10^",#digits(half)-1)), ex, sum(i=0,L,r^(-i))*1.)))));
