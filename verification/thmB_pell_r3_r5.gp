\\ Main-session check of Theorem P5 and Corollary P3 (own code).
L=1418891*y^7+839204*y^6*z-130548*y^5*z^2-131340*y^4*z^3+1815*y^3*z^4+7458*y^2*z^5+77*y*z^6-154*z^7;
A=11*y^2-z^2; m=88*y^2-18*y*z+z^2; g=17*y^2+3*y*z-z^2;
print("(I5) 27 y^5 L == A^5 m + g^6 : ", 27*y^5*L == A^5*m + g^6);
gs=subst(subst(g,y,Y),z,Z); print("g invariant under (y,z)->(3y+z,17y+6z): ", subst(subst(gs,Y,3*y+z),Z,17*y+6*z)==g);
\\ r = 3
Q=3*x^2+6*x*w-w^2;
print("(I3) 64x^3w + (x-w)^3(9x-w) == Q^2 : ", 64*x^3*w+(x-w)^3*(9*x-w) == Q^2);
Qs=subst(subst(Q,x,X),w,W); print("Q invariant under (x,w)->(x+2w,6x+13w): ", subst(subst(Qs,X,x+2*w),W,6*x+13*w)==Q);
Bpart(N,r)={my(f=factor(N)); prod(i=1,#f~, if(f[i,2]>=r, f[i,1]^f[i,2], 1))};
{my(Y=0,Z=1); for(k=1,8, [Y,Z]=[3*Y+Z,17*Y+6*Z];
   my(Av=subst(subst(A,y,Y),z,Z), mv=subst(subst(m,y,Y),z,Z), gv=subst(subst(g,y,Y),z,Z), n=Av^5*mv, n1=n+1, Lv=subst(subst(L,y,Y),z,Z));
   my(N=min(abs(n),abs(n1)), cert=abs(Av)^5*Y^5, ok=(n1==27*Y^5*Lv) && gv==-1 && (abs(abs(n)-abs(n1))==1));
   my(s=Strprintf("r=5 k=%d (y,z)=(%d,%d) g=%d consecutive:%d  digits N=%d  cert/N^(5/4)=%.6f", k, Y, Z, gv, ok, #digits(N), cert/N^(5/4)));
   if(k<=3, my(bb=Bpart(abs(n),5)*Bpart(abs(n1),5)); s=Strprintf("%s  true B5B5/N^(5/4)=%.4f  (N=%d)", s, bb/N^(5/4), if(k==1,N,0)));
   print(s));}
{my(X=0,Wv=1); for(k=1,8, [X,Wv]=[X+2*Wv,6*X+13*Wv];
   my(a=64*X^3*Wv, b=a-1, cert=64*abs(X)^3*abs(X-Wv)^3, ok=(b==-(X-Wv)^3*(9*X-Wv)) && subst(subst(Q,x,X),w,Wv)^2==1);
   my(s=Strprintf("r=3 k=%d (x,w)=(%d,%d) identity:%d digits=%d cert/n^(3/2)=%.6f", k, X, Wv, ok, #digits(a), cert/a^(3/2)));
   if(k<=2, s=Strprintf("%s  pair %d,%d  true B3B3/n^(3/2)=%.4f", s, b, a, Bpart(a,3)*Bpart(b,3)/a^(3/2))); print(s));}
